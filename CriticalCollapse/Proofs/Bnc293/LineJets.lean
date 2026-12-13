module

public import CriticalCollapse.Proofs.Bnc293.Directional

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Finset LocexLean LocexJet2 Loc4 Loc4b

/-- The outgoing cone u=c in physical (rho,t) coordinates,
 and arXiv v1 L.892. -/
noncomputable def outgoingPhysicalLine (c v : ℝ) : ℝ × ℝ := ((v-c)/2,(v+c)/2)

/-- Graph node BN-06: iterated
within-cone derivatives equal the ambient outgoing directional derivatives. -/
theorem bn06_line_iterated {D : Set (ℝ × ℝ)} {J : Set ℝ}
    (hD : UniqueDiffOn ℝ D) (hJ : UniqueDiffOn ℝ J) (c : ℝ)
    (hm : MapsTo (outgoingPhysicalLine c) J D) (n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) :
    ∀ v ∈ J, iteratedDerivWithin n (fun s => f (outgoingPhysicalLine c s)) J v =
      (dirD D (1/2,1/2))^[n] f (outgoingPhysicalLine c v) := by
  have hl (v : ℝ) : HasDerivWithinAt (outgoingPhysicalLine c) ((1/2 : ℝ),(1/2 : ℝ)) J v := by
    convert
      ((((hasDerivAt_id v).sub_const c).div_const 2).prodMk
        (((hasDerivAt_id v).add_const c).div_const 2)).hasDerivWithinAt (s := J) using 1
    rfl
  induction n with
  | zero => intro v hv; rfl
  | succ n ih =>
    have hn : ContDiffOn ℝ n f D := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hg : ContDiffOn ℝ 1 ((dirD D (1/2,1/2))^[n] f) D :=
      contDiffOn_iterate_dirD hD n 1 (by simpa [Nat.add_comm] using hf)
    intro v hv
    rw [iteratedDerivWithin_succ, derivWithin_congr (ih hn) (ih hn v hv),
      Function.iterate_succ_apply']
    exact ((hg.differentiableOn one_ne_zero _ (hm hv)).hasFDerivWithinAt.comp_hasDerivWithinAt
      v (hl v) hm).derivWithin (hJ v hv)

/-- Graph node BN-06: the binomial
centre formula gives the actual one-sided cone derivatives at the vertex. -/
theorem bn06_coneJet_eq_centreJet {D : Set (ℝ × ℝ)} {I J : Set ℝ}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J)
    (hc : ∀ t ∈ I, ((0 : ℝ),t) ∈ D) {c : ℝ} (hcI : c ∈ I) (hcJ : c ∈ J)
    (hm : MapsTo (outgoingPhysicalLine c) J D) (n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) :
    iteratedDerivWithin n (fun s => f (outgoingPhysicalLine c s)) J c =
      outgoingCentreJet I (centreJet D f) n c := by
  rw [bn06_line_iterated hD hJ c hm n hf c hcJ,
    bn06_outgoingCentreJet_eq_directional hD hcl hI hc n hf hcI]
  simp [outgoingPhysicalLine]

end CriticalCollapse.Bnc293
