/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DistributedDetectionDisproof

set_option autoImplicit false

/-!
# Axiom Audit for `DistributedDetectionDisproof`

Prints the axiom dependencies of both public compared refutation theorems matching `Challenge.lean`
and `comparator.json`. Both must depend only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorryAx`, zero `Lean.ofReduceBool`, and zero
`Lean.trustCompiler`.
-/

#print axioms Arxiv1903_05819.not_conjecture_5_strictly_positive
#print axioms Arxiv1903_05819.not_conjecture_5
