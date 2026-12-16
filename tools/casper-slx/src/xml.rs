//! Bounded XML tree for one SLX archive member. Never expand DTDs or extract files.
use anyhow::{Context, Result, bail, ensure};
use quick_xml::{Reader, escape::resolve_xml_entity, events::Event};
use std::collections::BTreeMap;

#[derive(Default)]
pub(crate) struct Node {
    pub tag: String,
    attrs: BTreeMap<String, String>,
    pub text: String,
    pub children: Vec<Node>,
}

impl Node {
    pub fn attr(&self, key: &str) -> Option<&str> {
        self.attrs.get(key).map(String::as_str)
    }

    pub fn all<'a>(&'a self, tag: &'a str) -> impl Iterator<Item = &'a Self> {
        self.children.iter().filter(move |n| n.tag == tag)
    }

    pub fn child(&self, tag: &str) -> Option<&Self> {
        self.children.iter().find(|n| n.tag == tag)
    }

    pub fn property(&self, name: &str) -> Option<&str> {
        self.all("P")
            .find(|p| p.attr("Name") == Some(name))
            .map(Self::value)
    }

    pub fn value(&self) -> &str {
        self.attr("Value")
            .or_else(|| self.child("Value").map(Self::value))
            .or_else(|| self.attr("Ref"))
            .unwrap_or(&self.text)
    }
}

pub(crate) fn parse(data: &[u8]) -> Result<Node> {
    let mut reader = Reader::from_reader(data);
    reader.config_mut().expand_empty_elements = true;
    let mut stack = vec![Node::default()];
    loop {
        let top = stack.last_mut().context("missing XML root")?;
        match reader.read_event()? {
            Event::Start(e) => {
                ensure!(stack.len() <= 192, "XML nesting limit exceeded");
                let mut node = Node {
                    tag: std::str::from_utf8(e.local_name().as_ref())?.into(),
                    ..Node::default()
                };
                for attr in e.attributes() {
                    let attr = attr?;
                    node.attrs.insert(
                        std::str::from_utf8(attr.key.as_ref())?.into(),
                        attr.decode_and_unescape_value(reader.decoder())?
                            .into_owned(),
                    );
                }
                stack.push(node);
            }
            Event::End(_) => {
                let node = stack.pop().context("unexpected closing tag")?;
                stack
                    .last_mut()
                    .context("unexpected closing tag")?
                    .children
                    .push(node);
            }
            Event::Text(t) => top.text.push_str(&t.xml_content()?),
            Event::CData(t) => top.text.push_str(&t.decode()?),
            Event::GeneralRef(r) => {
                if let Some(c) = r.resolve_char_ref()? {
                    top.text.push(c);
                } else {
                    top.text
                        .push_str(resolve_xml_entity(&r.decode()?).context("unknown XML entity")?);
                }
            }
            Event::DocType(_) => bail!("DTD not supported"),
            Event::Eof => break,
            _ => {}
        }
    }
    ensure!(stack.len() == 1, "unclosed XML element");
    let mut root = stack.pop().context("missing document")?;
    ensure!(
        root.children.len() == 1 && root.text.trim().is_empty(),
        "expected one XML root"
    );
    root.children.pop().context("empty XML")
}
