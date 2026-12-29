# Wiki source

These pages are the canonical Markdown sources for the planned public GitHub
wiki. They are maintained in the software repository, reviewed with the Lean
code, and can be read here before the wiki is enabled.

- [Home](Home.md)
- [Mathematical statements](Mathematical-statements.md)
- [Proof architecture](Proof-architecture.md)
- [Validation markers](Validation-markers.md)
- [Reproducing the verification](Reproducing-the-verification.md)

## Publication

After the author makes the repository public and enables its GitHub wiki,
initialize the wiki by creating its Home page if necessary. Clone the wiki
repository and copy the reviewed pages from a verified software checkout:

```sh
git clone https://github.com/janhubicka/lean-steiner-EPPA.wiki.git /tmp/steiner-eppa-wiki
cp docs/wiki/{Home,Mathematical-statements,Proof-architecture,Validation-markers,Reproducing-the-verification,_Sidebar}.md /tmp/steiner-eppa-wiki/
git -C /tmp/steiner-eppa-wiki add .
git -C /tmp/steiner-eppa-wiki diff --cached --stat
git -C /tmp/steiner-eppa-wiki commit -m "Publish Steiner EPPA formalization wiki"
git -C /tmp/steiner-eppa-wiki push
```

Review the staged diff and check the rendered pages and links after
publication. The wiki is not itself a release or evidence of passing CI;
the exact source revision and release audit remain authoritative. Do not copy
this README into the wiki. Internal page links use GitHub wiki page names.
