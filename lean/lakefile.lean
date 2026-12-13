import Lake
open Lake DSL

package «AKConjecture8» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «AKConjecture8» where
  roots := #[`AKConjecture8.OrdField, `AKConjecture8.CoreIdentities, `AKConjecture8.FiniteMatrixCore, `AKConjecture8.SimplexSharpness]
