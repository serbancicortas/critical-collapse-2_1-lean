module

public import CriticalCollapse.Proofs.C3Fwd.JetErrorClosure
public import CriticalCollapse.Proofs.GtCt14d.NormBridge
public import CriticalCollapse.Proofs.P51x289.LocalLimit

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set Filter Topology P51x289 GtCt14 C3Fwd _root_.CriticalCollapse.Inv

/-- P53G-CONV (P52-GAPS L268–270), finite-dimensional norm comparison.
All coordinate coefficients bound the full multilinear derivative. -/
theorem multilinear_coordinate_bound (j : ℕ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × ℝ) ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ d : Fin j → Fin 2, ‖A (fun i => coordDir (d i))‖ ≤ C) :
    ‖A‖ ≤ (2:ℝ)^j*C := by
  classical
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  let c : Fin j → Fin 2 → ℝ := fun i d => if d=0 then (v i).1 else (v i).2
  have hv : v=(fun i => ∑ d : Fin 2, c i d • coordDir d) := by
    funext i
    simp [c,Fin.sum_univ_two,coordDir]
  have hsum : A v = ∑ d : Fin j → Fin 2, A (fun i => c i (d i) • coordDir (d i)) := by
    calc
      A v = A (fun i => ∑ d : Fin 2, c i d • coordDir d) := congrArg A hv
      _ = _ := A.map_sum _
  rw [hsum]
  calc
    ‖∑ d : Fin j → Fin 2, A (fun i => c i (d i) • coordDir (d i))‖ ≤
        ∑ d : Fin j → Fin 2, ‖A (fun i => c i (d i) • coordDir (d i))‖ := norm_sum_le _ _
    _ ≤ ∑ _d : Fin j → Fin 2, C*∏ i, ‖v i‖ := by
      apply Finset.sum_le_sum
      intro d _hd
      rw [A.map_smul_univ,norm_smul,Real.norm_eq_abs,Finset.abs_prod]
      have hp : (∏ i, |c i (d i)|) ≤ ∏ i, ‖v i‖ := by
        apply Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
        intro i _hi
        dsimp only [c]
        split
        · exact norm_fst_le (v i)
        · exact norm_snd_le (v i)
      exact (mul_le_mul hp (hc d) (norm_nonneg _) (Finset.prod_nonneg (fun i _ => norm_nonneg _))).trans_eq (mul_comm _ _)
    _ = (2:ℝ)^j*C*∏ i, ‖v i‖ := by simp; ring

/-- P53G-CONV (P52-GAPS L268–270), all ordered coordinate errors give
the full Frechet jet error, including every boundary point. -/
theorem frechet_error_of_jetDist {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) {n : ℕ} {f g : ℝ × ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D)
    (he : JetDist n D f g C) :
    ∀ j ≤ n, ∀ p ∈ D,
      ‖iteratedFDerivWithin ℝ j f D p-iteratedFDerivWithin ℝ j g D p‖ ≤ (2:ℝ)^n*C := by
  intro j hj p hp
  have cf : ContDiffOn ℝ (j:ℕ) f D := hf.of_le (by exact_mod_cast hj)
  have cg : ContDiffOn ℝ (j:ℕ) g D := hg.of_le (by exact_mod_cast hj)
  have hd := jetDist_sub hD cf cg (p53gConv_jet_order_le hj he)
  have hc := jetBound_fieldPartial hD (cf.sub cg) hd p hp
  have hb := multilinear_coordinate_bound j
    (iteratedFDerivWithin ℝ j (fun q => f q-g q) D p) hC
    (fun d => by simpa only [Real.norm_eq_abs,fieldPartial] using hc d)
  rw [show (fun q => f q-g q) = f-g from rfl,
    iteratedFDerivWithin_sub_apply (cf p hp) (cg p hp) hD hp] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hC)


/-- P53G-CONV (P52-GAPS L245–273), compact analytic bridge: rates to a
classical reference give absolute and pairwise bounds for every Frechet
jet, together with uniform convergence. The constant precedes both
family parameters and the derivative order. -/
theorem compact_reference_rates_actual (m : ℕ)
    {S : Set (ℝ × ℝ)} {F : ℝ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {ε₀ C χ : ℝ} (hS : IsCompact S) (hD : UniqueDiffOn ℝ S)
    (hf : ContDiffOn ℝ m f S) (hε₀ : 0 < ε₀) (hC : 0 ≤ C) (hχ : 0 < χ)
    (hrate : ∀ ε ∈ Ioc 0 ε₀, ∀ j ≤ m, ∀ p ∈ S,
      ‖iteratedFDerivWithin ℝ j (F ε) S p-iteratedFDerivWithin ℝ j f S p‖ ≤ C*ε^χ) :
    (∃ M : ℝ, 0 < M ∧ ∀ δ ε : ℝ, 0 < δ → δ < ε → ε ≤ ε₀ →
      ∀ j ≤ m, ∀ p ∈ S,
        ‖iteratedFDerivWithin ℝ j (F ε) S p‖ ≤ M ∧
        ‖iteratedFDerivWithin ℝ j (F δ) S p-iteratedFDerivWithin ℝ j (F ε) S p‖ ≤ M*ε^χ) ∧
    (∀ j ≤ m, TendstoUniformlyOn (fun ε => iteratedFDerivWithin ℝ j (F ε) S)
      (iteratedFDerivWithin ℝ j f S) (𝓝[>] (0:ℝ)) S) := by
  obtain ⟨L,hL,hbound⟩ := C3Fwd.p53gConv_compact_jet_bound m hS hD hf
  have hp : 0 ≤ ε₀^χ := Real.rpow_nonneg hε₀.le _
  let M := L+C*ε₀^χ+2*C+1
  have hM : 0 < M := by dsimp [M]; nlinarith
  have hLM : L+C*ε₀^χ ≤ M := by dsimp [M]; linarith
  have hCM : 2*C ≤ M := by dsimp [M]; nlinarith
  constructor
  · refine ⟨M,hM,?_⟩
    intro δ ε hδ hδε hεε₀ j hj p hpS
    have hε : 0 < ε := hδ.trans hδε
    have hpow := Real.rpow_le_rpow hδ.le hδε.le hχ.le
    have hpow₀ := Real.rpow_le_rpow hε.le hεε₀ hχ.le
    have he := hrate ε ⟨hε,hεε₀⟩ j hj p hpS
    have hd := hrate δ ⟨hδ,hδε.le.trans hεε₀⟩ j hj p hpS
    constructor
    · exact (norm_le_norm_sub_add _ _).trans
        ((add_le_add he (hbound j hj p hpS)).trans
          ((by nlinarith : C*ε^χ+L ≤ L+C*ε₀^χ).trans hLM))
    · have ht := dist_triangle (iteratedFDerivWithin ℝ j (F δ) S p)
        (iteratedFDerivWithin ℝ j f S p) (iteratedFDerivWithin ℝ j (F ε) S p)
      simp only [dist_eq_norm] at ht
      rw [norm_sub_rev (iteratedFDerivWithin ℝ j f S p)] at ht
      have hnonneg := Real.rpow_nonneg hε.le χ
      calc
        _ ≤ C*δ^χ+C*ε^χ := ht.trans (add_le_add hd he)
        _ ≤ (2*C)*ε^χ := by nlinarith
        _ ≤ M*ε^χ := mul_le_mul_of_nonneg_right hCM hnonneg
  · intro j hj
    have hc : ContinuousAt (fun ε : ℝ => C*ε^χ) 0 := continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hχ.le))
    have ht : Tendsto (fun ε : ℝ => C*ε^χ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [Real.zero_rpow hχ.ne',mul_zero] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    rw [Metric.tendstoUniformlyOn_iff]
    intro d hd
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds,
      ht.eventually (eventually_lt_nhds hd)] with ε hε hεε₀ he
    intro p hpS
    simpa only [dist_eq_norm,norm_sub_rev] using (hrate ε ⟨hε,hεε₀.le⟩ j hj p hpS).trans_lt he


/-- P53G-CONV (P52-GAPS L245–273), actual joint-jet rates imply local
classical convergence and compact C1 bounds, with constants fixed before
both auxiliary parameters. Every compact includes its closed edges. -/
theorem exterior_classical_reference_rates (m : ℕ) {a T χ : ℝ}
    {F : ℝ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} (hT : 0 < T) (hχ : 0 < χ)
    (hf : ContDiffOn ℝ m f (exterior a T))
    (hF : ∀ ε : ℝ, 0 < ε → ε < -a → ContDiffOn ℝ m (F ε) (exteriorAux a ε T))
    (hrate : ∀ ε₀ ∈ Ioo 0 (-a), ∃ C ≥ 1, ∀ ε ∈ Ioc 0 ε₀,
      JetDist m (exteriorAux a ε₀ T) (F ε) f (C*ε^χ)) :
    (∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < -a → ∃ M : ℝ, 0 < M ∧
      ∀ δ ε : ℝ, 0 < δ → δ < ε → ε ≤ ε₀ →
      let K := exteriorAux a ε₀ T
      ∀ j ≤ m, ∀ p ∈ K,
        ‖iteratedFDerivWithin ℝ j (F ε) K p‖ ≤ M ∧
        ‖iteratedFDerivWithin ℝ j (F δ) K p-iteratedFDerivWithin ℝ j (F ε) K p‖ ≤ M*ε^χ) ∧
    localCkLimit m a T F f := by
  have compact (ε₀ : ℝ) (hε₀ : 0 < ε₀) (hε₀a : ε₀ < -a) :
      (∃ M : ℝ, 0 < M ∧ ∀ δ ε : ℝ, 0 < δ → δ < ε → ε ≤ ε₀ →
        ∀ j ≤ m, ∀ p ∈ exteriorAux a ε₀ T,
          ‖iteratedFDerivWithin ℝ j (F ε) (exteriorAux a ε₀ T) p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (F δ) (exteriorAux a ε₀ T) p-
            iteratedFDerivWithin ℝ j (F ε) (exteriorAux a ε₀ T) p‖ ≤ M*ε^χ) ∧
      (∀ j ≤ m, TendstoUniformlyOn
        (fun ε => iteratedFDerivWithin ℝ j (F ε) (exteriorAux a ε₀ T))
        (iteratedFDerivWithin ℝ j f (exteriorAux a ε₀ T)) (𝓝[>] (0:ℝ))
        (exteriorAux a ε₀ T)) := by
    let K := exteriorAux a ε₀ T
    have ha : a < -ε₀ := by linarith only [hε₀a]
    have hD : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc ha).prod (uniqueDiffOn_Icc hT)
    have hKE : K ⊆ exterior a T := prod_mono
      (fun u hu => ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos hε₀)⟩) Subset.rfl
    have hfK := hf.mono hKE
    obtain ⟨C,hC,he⟩ := hrate ε₀ ⟨hε₀,hε₀a⟩
    have hrateF : ∀ ε ∈ Ioc 0 ε₀, ∀ j ≤ m, ∀ p ∈ K,
        ‖iteratedFDerivWithin ℝ j (F ε) K p-iteratedFDerivWithin ℝ j f K p‖ ≤
          ((2:ℝ)^m*C)*ε^χ := by
      intro ε hε
      have hsub : K ⊆ exteriorAux a ε T :=
        prod_mono (Icc_subset_Icc le_rfl (by linarith only [hε.2])) Subset.rfl
      have hh := frechet_error_of_jetDist hD
        (mul_nonneg (by linarith only [hC]) (Real.rpow_nonneg hε.1.le χ))
        ((hF ε hε.1 (hε.2.trans_lt hε₀a)).mono hsub) hfK (he ε hε)
      simpa only [mul_assoc] using hh
    exact compact_reference_rates_actual m (isCompact_Icc.prod isCompact_Icc) hD hfK hε₀
      (mul_nonneg (by positivity) (by linarith only [hC])) hχ hrateF
  exact ⟨fun ε₀ hε₀ hε₀a => (compact ε₀ hε₀ hε₀a).1,
    fun ε₀ hε₀ hε₀a => (compact ε₀ hε₀ hε₀a).2⟩


end CriticalCollapse.ExtOwnerC
