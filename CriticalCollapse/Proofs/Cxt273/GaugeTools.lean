module

public import CriticalCollapse.Proofs.Cext206.InverseHolder
public import CriticalCollapse.Proofs.Rho260.C3Estimates

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set DoubleNull YClass

/-- Graph node C3-UPG#base, restricted chart:
an increasing Ck interval chart restricts to an initial closed interval,
using its same inverse on the exact initial image. -/
theorem diffeo_restrict_initial {k : ℕ} {b d a : ℝ} {f g : ℝ → ℝ}
    (h : IsIncrDiffeoOn k f g (Icc 0 b) (Icc 0 d))
    (hzero : f 0 = 0) (ha : 0 < a) (hab : a ≤ b) :
    IsIncrDiffeoOn k f g (Icc 0 a) (Icc 0 (f a)) := by
  have hb : 0 < b := ha.trans_le hab
  have h0 : (0:ℝ) ∈ Icc 0 b := ⟨le_rfl,hb.le⟩
  have ha' : a ∈ Icc 0 b := ⟨ha.le,hab⟩
  have hfa : 0 < f a := by simpa only [hzero] using h.strictMonoOn h0 ha' ha
  have hfd : f a ≤ d := (h.mapsTo ha').2
  have hsub : Icc (0:ℝ) a ⊆ Icc 0 b := Icc_subset_Icc le_rfl hab
  have hjsub : Icc (0:ℝ) (f a) ⊆ Icc 0 d := Icc_subset_Icc le_rfl hfd
  have hg : MapsTo g (Icc 0 (f a)) (Icc 0 a) := by
    intro y hy
    have hgy := h.mapsTo_inv (hjsub hy)
    refine ⟨hgy.1,?_⟩
    by_contra hn
    have hh := h.strictMonoOn ha' hgy (lt_of_not_ge hn)
    rw [h.rightInvOn (hjsub hy)] at hh
    exact (not_lt_of_ge hy.2) hh
  refine ⟨ordConnected_Icc,ordConnected_Icc,
    ⟨0,⟨le_rfl,ha.le⟩,a,⟨ha.le,le_rfl⟩,ha.ne⟩,?_,hg,
    fun x hx => h.leftInvOn (hsub hx),fun y hy => h.rightInvOn (hjsub hy),
    h.contDiffOn.mono hsub,h.contDiffOn_inv.mono hjsub,h.strictMonoOn.mono hsub⟩
  intro x hx
  have hh := h.strictMonoOn.monotoneOn
  exact ⟨by simpa only [hzero] using hh h0 (hsub hx) hx.1,
    hh (hsub hx) ha' hx.2⟩

/-- Graph node C3-UPG#base, lower gauge jet: a classical C4 interval map has Lipschitz third derivative,
with the finite fourth-derivative sup norm as a constant. -/
theorem third_lipschitz_of_contDiffOn_four {a : ℝ} {g : ℝ → ℝ}
    (ha : 0 < a) (hg : ContDiffOn ℝ 4 g (Icc 0 a)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 a,
      |iteratedDerivWithin 3 g (Icc 0 a) x-iteratedDerivWithin 3 g (Icc 0 a) y| ≤ L*|x-y| := by
  refine ⟨supNorm a (iteratedDerivWithin 4 g (Icc 0 a)),supNorm_nonneg,?_⟩
  intro x hx y hy
  exact abs_sub_iter_le hg ha (by norm_num)
    (fun t ht => abs_le_supNorm hg le_rfl ht) hx hy

/-- Graph node C3-UPG#restart, lower gauge jet:
a C4 chart has Lipschitz third derivative on its arbitrary closed source interval. -/
theorem third_lipschitz_on_interval {a b : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ 4 g (Icc a b)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |iteratedDerivWithin 3 g (Icc a b) x-iteratedDerivWithin 3 g (Icc a b) y| ≤ L*|x-y| := by
  have hc := ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 3)
    (uniqueDiffOn_Icc hab)).mp hg).2
  have hh := Cext206.ctxGc_c1_holder_finite hab (le_refl (1:ℝ)) hc
  refine ⟨(ZClass.holderSemi1 1 (Icc a b) (iteratedDerivWithin 3 g (Icc a b))).toReal,
    ENNReal.toReal_nonneg,?_⟩
  intro x hx y hy
  simpa only [Real.rpow_one] using ZClass.abs_sub_le_holderSemi1 hh.ne hx hy

end CriticalCollapse.Cxt273
