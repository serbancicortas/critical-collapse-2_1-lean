module

public import CriticalCollapse.Proofs.B0x287.GlueDerivative

@[expose] public section

namespace CriticalCollapse.B0ChainA

open Set B0 B0x287

/-- Graph node B0-SOL#glue-across-C: equal
Frechet jets through m+1 give equal coordinate-partial jets through m. -/
theorem glue_partialJets {D1 D2 : Set (ℝ × ℝ)} {x : ℝ × ℝ}
    {f1 f2 : ℝ × ℝ → ℝ} {m : ℕ}
    (hD1 : UniqueDiffOn ℝ D1) (hD2 : UniqueDiffOn ℝ D2)
    (hx1 : x ∈ D1) (hx2 : x ∈ D2)
    (hf1 : ContDiffOn ℝ (m+1 : ℕ) f1 D1)
    (hf2 : ContDiffOn ℝ (m+1 : ℕ) f2 D2)
    (hjets : ∀ j ≤ m+1, iteratedFDerivWithin ℝ j f1 D1 x =
      iteratedFDerivWithin ℝ j f2 D2 x) (b : Bool) :
    ∀ j ≤ m, iteratedFDerivWithin ℝ j (reg41Partial b D1 f1) D1 x =
      iteratedFDerivWithin ℝ j (reg41Partial b D2 f2) D2 x := by
  intro j hj
  let L := ContinuousLinearMap.apply ℝ ℝ (reg41Dir b)
  change iteratedFDerivWithin ℝ j (L ∘ fderivWithin ℝ f1 D1) D1 x =
    iteratedFDerivWithin ℝ j (L ∘ fderivWithin ℝ f2 D2) D2 x
  have hd1 : ContDiffOn ℝ m (fderivWithin ℝ f1 D1) D1 :=
    hf1.fderivWithin hD1 (by norm_cast)
  have hd2 : ContDiffOn ℝ m (fderivWithin ℝ f2 D2) D2 :=
    hf2.fderivWithin hD2 (by norm_cast)
  rw [L.iteratedFDerivWithin_comp_left (hd1 x hx1) hD1 hx1 (by exact_mod_cast hj),
    L.iteratedFDerivWithin_comp_left (hd2 x hx2) hD2 hx2 (by exact_mod_cast hj),
    glue_fderivJets hD1 hD2 hx1 hx2 hjets j hj]

/-- Graph node B0-SOL#glue-across-C:
removing a pure coordinate word from matching jets loses exactly its length. -/
theorem glue_alongFrechetJets (b : Bool) (a m : ℕ)
    {D1 D2 : Set (ℝ × ℝ)} {x : ℝ × ℝ} {f1 f2 : ℝ × ℝ → ℝ}
    (hd1 : Reg41LocalDomain D1 D1) (hd2 : Reg41LocalDomain D2 D2)
    (hx1 : x ∈ D1) (hx2 : x ∈ D2)
    (hf1 : Reg41Smooth D1 f1) (hf2 : Reg41Smooth D2 f2)
    (hjets : ∀ j ≤ a+m, iteratedFDerivWithin ℝ j f1 D1 x =
      iteratedFDerivWithin ℝ j f2 D2 x) :
    ∀ j ≤ m, iteratedFDerivWithin ℝ j (reg41Along D1 b a f1) D1 x =
      iteratedFDerivWithin ℝ j (reg41Along D2 b a f2) D2 x := by
  induction a generalizing m with
  | zero => simpa only [Nat.zero_add, reg41Along] using hjets
  | succ a ih =>
    have hh : ∀ j ≤ a+(m+1), iteratedFDerivWithin ℝ j f1 D1 x =
        iteratedFDerivWithin ℝ j f2 D2 x := fun j hj => hjets j (by omega)
    exact glue_partialJets hd1.unique hd2.unique hx1 hx2
      (s1Along_contDiff hd1 b a (m+1) (hf1 _))
      (s1Along_contDiff hd2 b a (m+1) (hf2 _)) (ih (m+1) hh) b

/-- Graph node B0-SOL#glue-across-C: equal
Frechet jets through a+b give equality of the actual ordered mixed (a,b) partial. -/
theorem glue_mixedValue_of_frechet {a b : ℕ}
    {D1 D2 : Set (ℝ × ℝ)} {x : ℝ × ℝ} {f1 f2 : ℝ × ℝ → ℝ}
    (hd1 : Reg41LocalDomain D1 D1) (hd2 : Reg41LocalDomain D2 D2)
    (hx1 : x ∈ D1) (hx2 : x ∈ D2)
    (hf1 : Reg41Smooth D1 f1) (hf2 : Reg41Smooth D2 f2)
    (hjets : ∀ j ≤ a+b, iteratedFDerivWithin ℝ j f1 D1 x =
      iteratedFDerivWithin ℝ j f2 D2 x) :
    mixedUV D1 a b f1 x = mixedUV D2 a b f2 x := by
  have hv : ∀ j ≤ a, iteratedFDerivWithin ℝ j (reg41Along D1 false b f1) D1 x =
      iteratedFDerivWithin ℝ j (reg41Along D2 false b f2) D2 x :=
    glue_alongFrechetJets false b a hd1 hd2 hx1 hx2 hf1 hf2
      (fun j hj => hjets j (by omega))
  have hs1 : Reg41Smooth D1 (reg41Along D1 false b f1) :=
    fun k => s1Along_contDiff hd1 false b k (hf1 _)
  have hs2 : Reg41Smooth D2 (reg41Along D2 false b f2) :=
    fun k => s1Along_contDiff hd2 false b k (hf2 _)
  have hu := glue_alongFrechetJets true a 0 hd1 hd2 hx1 hx2 hs1 hs2
    (fun j hj => hv j (by omega)) 0 le_rfl
  have hh := congrArg (fun M => M (fun _ => (0 : ℝ × ℝ))) hu
  simpa only [iteratedFDerivWithin_zero_apply,mixedUV] using hh

end CriticalCollapse.B0ChainA
