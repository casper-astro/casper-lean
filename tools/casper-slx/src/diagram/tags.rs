//! Determine the boundary pins needed between a visible Goto and its Froms.
//! Paths name systems, never blocks in a flattened execution graph.
use crate::slx::{Block, Kind, System};
use std::collections::{BTreeMap, BTreeSet};

type Path = Vec<usize>;

pub fn child(b: &Block) -> Option<&System> {
    b.system
        .as_ref()
        .filter(|s| b.kind == Kind::Subsystem && b.mask_type.is_empty() && !s.blocks.is_empty())
}

#[derive(Default)]
pub struct Tags {
    pub inputs: BTreeSet<String>,
    pub outputs: BTreeSet<String>,
    pub children: BTreeMap<usize, Tags>,
}

#[derive(Default)]
struct Index {
    providers: BTreeMap<String, Vec<(Path, String)>>,
    consumers: Vec<(Path, String)>,
    scopes: BTreeSet<(Path, String)>,
}

impl Index {
    fn visit(&mut self, s: &System, path: &mut Path) {
        for (i, b) in s.blocks.iter().enumerate() {
            if let Some(sub) = child(b) {
                path.push(i);
                self.visit(sub, path);
                path.pop();
            }
            let Some(tag) = tag(b) else { continue };
            match b.block_type.as_str() {
                "Goto" if s.tag_drivers.contains_key(tag) => {
                    let visibility = b.params.get("TagVisibility").cloned().unwrap_or_default();
                    self.providers
                        .entry(tag.into())
                        .or_default()
                        .push((path.clone(), visibility));
                }
                "GotoTagVisibility" => {
                    self.scopes.insert((path.clone(), tag.into()));
                }
                "From" if !s.tag_drivers.contains_key(tag) => {
                    self.consumers.push((path.clone(), tag.into()))
                }
                _ => {}
            }
        }
    }

    fn visible(&self, path: &[usize], name: &str) -> Option<&Path> {
        let choices = self.providers.get(name)?;
        let mut best = None;
        let mut tie = false;
        for (provider, visibility) in choices {
            let scope = match visibility.as_str() {
                "local" => continue,
                "global" => &[][..],
                "scoped" => (0..=provider.len())
                    .rev()
                    .map(|n| &provider[..n])
                    .find(|p| self.scopes.contains(&(p.to_vec(), name.into())))
                    .unwrap_or(provider),
                _ => provider,
            };
            if !path.starts_with(scope) {
                continue;
            }
            let rank = if path.starts_with(provider) {
                provider.len() + 1
            } else {
                0
            };
            match best {
                Some((n, _)) if n > rank => {}
                Some((n, _)) if n == rank => tie = true,
                _ => {
                    best = Some((rank, provider));
                    tie = false;
                }
            }
        }
        best.filter(|_| !tie).map(|(_, p)| p)
    }
}

pub fn tag(b: &Block) -> Option<&str> {
    b.params
        .get("GotoTag")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
}

impl Tags {
    pub fn index(root: &System) -> Self {
        let mut index = Index::default();
        index.visit(root, &mut vec![]);
        let mut tree = Self::default();
        for (dest, tag) in &index.consumers {
            let Some(src) = index.visible(dest, tag) else {
                continue;
            };
            let shared = src.iter().zip(dest).take_while(|(a, b)| a == b).count();
            for (path, is_output) in [(src, true), (dest, false)] {
                let mut branch = &mut tree;
                for (depth, i) in path.iter().enumerate() {
                    branch = branch.children.entry(*i).or_default();
                    if depth >= shared {
                        if is_output {
                            &mut branch.outputs
                        } else {
                            &mut branch.inputs
                        }
                        .insert(tag.clone());
                    }
                }
            }
        }
        tree
    }
}
