import Lake
open Lake DSL

package verinf_proofs

@[default_target]
lean_lib VerInf where
  roots := #[`VerInf]
  globs := #[.andSubmodules `VerInf]
