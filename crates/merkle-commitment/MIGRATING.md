# Migrating

## To the hiding configs (#12)

- `Sha256HidingConfig<L, SYMBOL>` and `Blake3HidingConfig<L, SYMBOL>`, which
  took any leaf hasher, are now `Sha256BasedConfig` and `Blake3BasedConfig`,
  with the same parameters and behaviour; their tree types are
  `Sha256BasedTree` and `Blake3BasedTree`.
- `Sha256HidingConfig<SYMBOL, ENCODED>` and `Blake3HidingConfig<SYMBOL, ENCODED>`
  are new. They take no leaf hasher: the leaf is salted, with 32-byte salts.
- `commit_direct` exists only on trees with a direct leaf layer
  (`Sha256Config`, `Blake3Config`, `Tree::direct`).
- `TreeError` has a new variant, `Randomness`.

## To the keyed and slot entries

Nothing breaks: every earlier entry is still there and returns the same
digests. If you call `hash_leaves_into` or `hash_vertices_into` many times
per layer, derive the layer key once with `layer_key` and call the `_keyed`
entries instead; see [AGENTS.md](../../AGENTS.md).
