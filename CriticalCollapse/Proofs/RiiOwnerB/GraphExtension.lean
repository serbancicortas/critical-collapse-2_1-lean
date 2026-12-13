module

public import CriticalCollapse.Proofs.RiiOwnerB.LocalExtension

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set Filter Topology

/-- Graph nodes RII-C0B and RII-C0X (RII-MAIN-GAPS §5.1): a single continuous
extension on the entire region below C0-minus. Uniform vertical Lipschitz control
glues the local extensions, including at the initial endpoint. The bottom curve
may tend to zero at the excluded vertex; no rectangular collar is assumed. -/
theorem graphExtension_of_vertical_lipschitz {S : Set ℝ} {b : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {M L : ℝ}
    (hb : ContinuousOn b S) (hbneg : ∀ u ∈ S, b u < 0)
    (hbM : ∀ u ∈ S, |b u| ≤ M) (hL : 0 ≤ L)
    (hF : ContinuousOn F {p | p.1 ∈ S ∧ p.2 ∈ Ico (b p.1) 0})
    (hLip : ∀ u ∈ S, ∀ v ∈ Ico (b u) 0, ∀ w ∈ Ico (b u) 0,
      |F (u, v) - F (u, w)| ≤ L * |v - w|) :
    ∃ G : ℝ × ℝ → ℝ,
      ContinuousOn G {p | p.1 ∈ S ∧ p.2 ∈ Icc (b p.1) 0} ∧
      EqOn G F {p | p.1 ∈ S ∧ p.2 ∈ Ico (b p.1) 0} := by
  classical
  let P : Set (ℝ × ℝ) := {p | p.1 ∈ S ∧ p.2 ∈ Icc (b p.1) 0}
  let Q : Set (ℝ × ℝ) := {p | p.1 ∈ S ∧ p.2 ∈ Ico (b p.1) 0}
  let a : ℕ → ℝ × ℝ → ℝ := fun n p => b p.1 / ((n : ℝ) + 1)
  let f : ℕ → ℝ × ℝ → ℝ := fun n p => F (p.1, min p.2 (a n p))
  have ha (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ P) : a n p ∈ Ico (b p.1) 0 := by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    have hd : 0 < (n : ℝ) + 1 := by positivity
    refine ⟨?_, div_neg_of_neg_of_pos (hbneg p.1 hp.1) hd⟩
    apply (le_div_iff₀ hd).2
    nlinarith [hbneg p.1 hp.1]
  have hmem (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ P) :
      (p.1, min p.2 (a n p)) ∈ Q :=
    ⟨hp.1, le_min hp.2.1 (ha n p hp).1,
      (min_le_right _ _).trans_lt (ha n p hp).2⟩
  have hfc (n : ℕ) : ContinuousOn (f n) P := by
    have hbc : ContinuousOn (fun p : ℝ × ℝ => b p.1) P :=
      hb.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    apply hF.comp _ (hmem n)
    intro p hp
    exact continuous_fst.continuousWithinAt.prodMk
      (continuous_snd.continuousWithinAt.inf ((hbc p hp).div_const _))
  have hab (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ P) :
      |a n p| ≤ M / ((n : ℝ) + 1) := by
    dsimp [a]
    rw [abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
    exact div_le_div_of_nonneg_right (hbM p.1 hp.1) (by positivity)
  have hlim : Tendsto (fun n : ℕ => M / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_const_nhds (x := M)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hC : UniformCauchySeqOn f atTop P := by
    apply Metric.uniformCauchySeqOn_iff.2
    intro ε hε
    have he : 0 < ε / (4 * (L + 1)) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds he))
    refine ⟨N, fun m hm n hn p hp => ?_⟩
    have hdiff : |min p.2 (a m p) - min p.2 (a n p)| < ε / (2 * (L + 1)) := by
      have hh := abs_min_sub_min_le_max p.2 (a m p) p.2 (a n p)
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at hh
      have ht := abs_sub (a m p) (a n p)
      have hbm := (hab m p hp).trans_lt (hN m hm)
      have hbn := (hab n p hp).trans_lt (hN n hn)
      have heq : ε / (2 * (L + 1)) =
          ε / (4 * (L + 1)) + ε / (4 * (L + 1)) := by
        field_simp
        ring
      linarith only [hh, ht, hbm, hbn, heq]
    have hh := hLip p.1 hp.1 _ (hmem m p hp).2 _ (hmem n p hp).2
    rw [Real.dist_eq]
    change |F (p.1, min p.2 (a m p)) - F (p.1, min p.2 (a n p))| < ε
    apply hh.trans_lt
    have hh' := mul_le_mul_of_nonneg_left hdiff.le hL
    have hsmall : L * (ε / (2 * (L + 1))) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2 * (L + 1))]
      nlinarith
    exact hh'.trans_lt hsmall
  have hex : ∀ p ∈ P, ∃ z : ℝ, Tendsto (fun n => f n p) atTop (𝓝 z) := by
    intro p hp
    exact cauchy_map_iff_exists_tendsto.1 (hC.cauchy_map hp)
  choose g hg using hex
  let G : ℝ × ℝ → ℝ := fun p => if hp : p ∈ P then g p hp else 0
  have hG : ∀ p ∈ P, Tendsto (fun n => f n p) atTop (𝓝 (G p)) := by
    intro p hp
    simpa only [G, dite_eq_left hp] using hg p hp
  refine ⟨G, (hC.tendstoUniformlyOn_of_tendsto hG).continuousOn
    (Frequently.of_forall hfc), ?_⟩
  intro p hp
  have hpP : p ∈ P := ⟨hp.1, hp.2.1, hp.2.2.le⟩
  have hzero : Tendsto (fun n => a n p) atTop (𝓝 0) := by
    simpa only [a, mul_one_div, mul_zero] using
      (tendsto_const_nhds (x := b p.1)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_nhds_unique (hG p hpP)
  apply tendsto_const_nhds.congr'
  filter_upwards [hzero.eventually (lt_mem_nhds hp.2.2)] with n hn
  simp only [f, min_eq_left hn.le, Prod.mk.eta]

/-- Graph nodes RII-C0B and RII-C0X (RII-MAIN-GAPS §5.1): the global extension
criterion expressed with the actual vertical derivative, rather than a separate
Lipschitz assumption. -/
theorem graphExtension_of_derivative_bound {S : Set ℝ} {b : ℝ → ℝ}
    {F dF : ℝ × ℝ → ℝ} {M L : ℝ}
    (hb : ContinuousOn b S) (hbneg : ∀ u ∈ S, b u < 0)
    (hbM : ∀ u ∈ S, |b u| ≤ M) (hL : 0 ≤ L)
    (hF : ContinuousOn F {p | p.1 ∈ S ∧ p.2 ∈ Ico (b p.1) 0})
    (hd : ∀ u ∈ S, ∀ V ∈ Ico (b u) 0,
      HasDerivWithinAt (fun W => F (u, W)) (dF (u, V)) (Ico (b u) 0) V)
    (hbound : ∀ p, p.1 ∈ S → p.2 ∈ Ico (b p.1) 0 → |dF p| ≤ L) :
    ∃ G : ℝ × ℝ → ℝ,
      ContinuousOn G {p | p.1 ∈ S ∧ p.2 ∈ Icc (b p.1) 0} ∧
      EqOn G F {p | p.1 ∈ S ∧ p.2 ∈ Ico (b p.1) 0} := by
  apply graphExtension_of_vertical_lipschitz hb hbneg hbM hL hF
  intro u hu v hv w hw
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun V hV => hd u hu V hV)
    (fun V hV => by simpa only [Real.norm_eq_abs] using hbound (u, V) hu hV)
    (convex_Ico (b u) 0) hw hv
  simpa only [Real.norm_eq_abs] using H

end CriticalCollapse.RiiOwnerB
