module

public import CriticalCollapse.Proofs.BnChainB.IntegralJets
public import CriticalCollapse.Proofs.BnChainD.EqualRadius

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology

/-- Graph node BNC-07: convergence of
ambient outgoing jets on a fixed cone segment gives convergence of
its actual closed-interval jets. The ambient domains may vary with
the sequence index. In particular the centre endpoint is included. -/
theorem bnc07_slice_jet_limit {a b : ℝ} (hab : a < b)
    {D : ℕ → Set (ℝ × ℝ)} {D₀ : Set (ℝ × ℝ)}
    (hD : ∀ n, UniqueDiffOn ℝ (D n)) (hD₀ : UniqueDiffOn ℝ D₀)
    {f : ℕ → ℝ × ℝ → ℝ} {f₀ : ℝ × ℝ → ℝ}
    (hf : ∀ n, ContDiffOn ℝ 2 (f n) (D n))
    (hf₀ : ContDiffOn ℝ 2 f₀ D₀)
    (hm : ∀ᶠ n in atTop, ∀ ξ ∈ Icc a b, (a,ξ) ∈ D n)
    (hm₀ : ∀ ξ ∈ Icc a b, (a,ξ) ∈ D₀)
    (hl : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => ((partialV (D n))^[j] (f n)))
      ((partialV D₀)^[j] f₀) atTop ({a} ×ˢ Icc a b)) :
    ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (fun ξ => f n (a,ξ)) (Icc a b))
      (iteratedDerivWithin j (fun ξ => f₀ (a,ξ)) (Icc a b)) atTop (Icc a b) := by
  intro j hj
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [hm,Metric.tendstoUniformlyOn_iff.mp (hl j hj) δ hδ]
    with n hmn hn ξ hξ
  rw [BnChainB.bncdTU_slice_jet (hD n) (uniqueDiffOn_Icc hab) a hmn j
      ((hf n).of_le (by exact_mod_cast hj)) ξ hξ,
    BnChainB.bncdTU_slice_jet hD₀ (uniqueDiffOn_Icc hab) a hm₀ j
      (hf₀.of_le (by exact_mod_cast hj)) ξ hξ]
  exact hn (a,ξ) ⟨rfl,hξ⟩

/-- Graph nodes BN-15 and BN-16:
the actual radial jet on a larger cone image restricts to the same
within-interval jet on the common radius interval, at both endpoints.
The functions may be different outside the common interval. -/
theorem bn_common_radius_jet_restriction {k j : ℕ} {H R : ℝ}
    (hH : 0 < H) (hHR : H ≤ R) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Icc 0 R)) (he : EqOn g f (Icc 0 H))
    (hj : j ≤ k) :
    EqOn (iteratedDerivWithin j g (Icc 0 H))
      (iteratedDerivWithin j f (Icc 0 R)) (Icc 0 H) := by
  intro ρ hρ
  rw [iteratedDerivWithin_congr he hρ,
    iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset (Icc_subset_Icc le_rfl hHR)
      (uniqueDiffOn_Icc hH) (uniqueDiffOn_Icc (hH.trans_le hHR))
      (hf.of_le (by exact_mod_cast hj)) hρ]

/-- Graph node BN-15: a uniform
C3 bound on the full radial image restricts to the source common
interval, including zero. This supplies the missing derivative-domain
transfer in the piecewise norm assembly. -/
theorem bn15_of_radial_size {εFam H : ℝ} (hH : 0 < H)
    {R : ℝ → ℝ} {d : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hreg : ∀ ε ∈ Ioo 0 εFam, ContDiffOn ℝ 3 (d ε) (Icc 0 (R ε)))
    (hmargin : ∀ ε ∈ Ioo 0 εFam, H ≤ R ε)
    (hsize : ∃ C > 0, ∀ ε ∈ Ioo 0 εFam, ∀ j ≤ 3, ∀ ρ ∈ Icc 0 (R ε),
      |iteratedDerivWithin j (d ε) (Icc 0 (R ε)) ρ| ≤ C)
    (hg : ContDiffOn ℝ 3 g (Icc 0 H)) :
    (∀ lam ∈ Ioc (-εFam) 0,
      ContDiffOn ℝ 3 (if lam < 0 then d (-lam) else g) (Icc 0 H)) ∧
    ∃ M : ℝ, ∀ lam ∈ Ioc (-εFam) 0,
      YClass.ckNorm 3 H (if lam < 0 then d (-lam) else g) ≤ M := by
  constructor
  · intro lam hlam
    by_cases hn : lam < 0
    · rw [ite_eq_left hn]
      have hε : -lam ∈ Ioo 0 εFam := ⟨by linarith,by linarith [hlam.1]⟩
      exact (hreg _ hε).mono (Icc_subset_Icc le_rfl (hmargin _ hε))
    · rw [ite_eq_right hn]
      exact hg
  obtain ⟨C,hC,hsize⟩ := hsize
  refine ⟨max C (YClass.ckNorm 3 H g),?_⟩
  intro lam hlam
  by_cases hneg : lam < 0
  · rw [ite_eq_left hneg]
    have hε : -lam ∈ Ioo 0 εFam := ⟨by linarith,by linarith [hlam.1]⟩
    apply le_trans (b := C) _ (le_max_left _ _)
    apply YClass.ckNorm_le hC.le
    intro j hj ρ hρ
    rw [bn_common_radius_jet_restriction hH (hmargin _ hε) (hreg _ hε)
      (fun _ _ => rfl) hj hρ]
    exact hsize _ hε j hj ρ ((Icc_subset_Icc le_rfl (hmargin _ hε)) hρ)
  · rw [ite_eq_right hneg]
    exact le_max_right _ _

/-- Graph node BN-16: the complete
common-radius scalar estimate on the full cone image restricts to
[0,r_in]. The radius-error clause is retained as part of the complete
BN-05e analytic conclusion; the old-width background interval keeps
both endpoint derivatives meaningful. -/
theorem bn16_of_equal_radius_estimates {εFam H Rbg W U c η : ℝ}
    (hH : 0 < H) (hbg : H ≤ Rbg)
    {R : ℝ → ℝ} {d : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    {re : ℝ → ℝ → ℝ} {rbg : ℝ → ℝ}
    (hreg : ∀ ε ∈ Ioo 0 εFam, ContDiffOn ℝ 2 (d ε) (Icc 0 (R ε)))
    (hg : ContDiffOn ℝ 3 g (Icc 0 Rbg))
    (hmargin : ∀ ε ∈ Ioo 0 εFam, H ≤ R ε)
    (hBn05e : ∃ C > 0,
      (∀ ε ∈ Ioo 0 εFam, ∀ j ≤ 2, ∀ ρ ∈ Icc 0 (R ε),
        |iteratedDerivWithin j (d ε) (Icc 0 (R ε)) ρ-
          iteratedDerivWithin j g (Icc 0 Rbg) ρ| ≤ C*ε) ∧
      ∀ ε ∈ Ioo 0 εFam, ∀ w ∈ Icc 0 W,
        |re ε w-rbg w| ≤ C*ε*|U|^(c^2+2-2*η)) :
    ∃ C > 0, ∀ ε ∈ Ioo 0 εFam, ∀ j ≤ 2, ∀ ρ ∈ Icc 0 H,
      |iteratedDerivWithin j (d ε) (Icc 0 H) ρ-
        iteratedDerivWithin j g (Icc 0 H) ρ| ≤ C*ε := by
  obtain ⟨C,hC,he,_⟩ := hBn05e
  refine ⟨C,hC,?_⟩
  intro ε hε j hj ρ hρ
  rw [bn_common_radius_jet_restriction hH (hmargin _ hε) (hreg _ hε)
      (fun _ _ => rfl) hj hρ,
    bn_common_radius_jet_restriction hH hbg hg (fun _ _ => rfl)
      (by omega : j ≤ 3) hρ]
  exact he ε hε j hj ρ ((Icc_subset_Icc le_rfl (hmargin _ hε)) hρ)

end CriticalCollapse.BnChainD
