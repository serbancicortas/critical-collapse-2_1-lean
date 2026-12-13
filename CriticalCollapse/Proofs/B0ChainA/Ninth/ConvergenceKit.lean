module

public import CriticalCollapse.Proofs.C3Fwd.JetErrorClosure
public import CriticalCollapse.Proofs.GtCt14d.NormBridge
public import CriticalCollapse.Proofs.P51x289.LocalLimit

@[expose] public section
namespace CriticalCollapse.B0ChainANinth
open Set Filter Topology GtCt14 C3Fwd _root_.CriticalCollapse.Inv

/-- P53G-CONV (P52-GAPS L268–270), finite-dimensional norm comparison.
All coordinate coefficients bound the full multilinear derivative. -/
theorem p53gConv_multilinear_coordinate_bound (j : ℕ)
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
  have hAv : A v = ∑ d : Fin j → Fin 2, A (fun i => c i (d i) • coordDir (d i)) := by
    conv_lhs => rw [hv,A.map_sum]
  rw [hAv]
  calc
    ‖∑ d : Fin j → Fin 2, A (fun i => c i (d i) • coordDir (d i))‖ ≤
        ∑ d : Fin j → Fin 2, ‖A (fun i => c i (d i) • coordDir (d i))‖ := norm_sum_le _ _
    _ ≤ ∑ _d : Fin j → Fin 2, C*∏ i, ‖v i‖ := by
      apply Finset.sum_le_sum
      intro d _hd
      rw [A.map_smul_univ,norm_smul,Real.norm_eq_abs,Finset.abs_prod]
      have hp : (∏ i, |c i (d i)|) ≤ ∏ i, ‖v i‖ := by
        apply Finset.prod_le_prod₀ (f := fun i => |c i (d i)|) (g := fun i => ‖v i‖)
          (fun i _ => abs_nonneg _)
        intro i _hi
        dsimp only [c]
        split
        · exact norm_fst_le (v i)
        · exact norm_snd_le (v i)
      exact (mul_le_mul hp (hc d) (norm_nonneg _) (Finset.prod_nonneg (fun i _ => norm_nonneg _))).trans_eq (mul_comm _ _)
    _ = (2:ℝ)^j*C*∏ i, ‖v i‖ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]; ring

/-- P53G-CONV (P52-GAPS L268–270), all ordered coordinate errors give
the full Frechet jet error, including every boundary point. -/
theorem p53gConv_frechet_error_of_jetDist {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) {n : ℕ} {f g : ℝ × ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D)
    (he : JetDist n D f g C) :
    ∀ j ≤ n, ∀ p ∈ D,
      ‖iteratedFDerivWithin ℝ j f D p-iteratedFDerivWithin ℝ j g D p‖ ≤ (2:ℝ)^n*C := by
  intro j hj p hp
  have cf : ContDiffOn ℝ j f D := hf.of_le (show (j : WithTop ℕ∞) ≤ n from by exact_mod_cast hj)
  have cg : ContDiffOn ℝ j g D := hg.of_le (show (j : WithTop ℕ∞) ≤ n from by exact_mod_cast hj)
  have hd := jetDist_sub hD cf cg (p53gConv_jet_order_le hj he)
  have hc := jetBound_fieldPartial hD (cf.sub cg) hd p hp
  have hb := p53gConv_multilinear_coordinate_bound j
    (iteratedFDerivWithin ℝ j (fun q => f q-g q) D p) hC
    (fun d => by simpa only [Real.norm_eq_abs, fieldPartial] using hc d)
  change ‖iteratedFDerivWithin ℝ j (f-g) D p‖ ≤ (2:ℝ)^j*C at hb
  rw [iteratedFDerivWithin_sub_apply (cf p hp) (cg p hp) hD hp] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hC)



/-- Graph predecessor P53G-CONV, compact C1/C2 assembly (P52-GAPS
L.249-270): actual ordered derivative rates imply full Frechet bounds,
ordered Cauchy rates and uniform convergence on the same closed carrier. -/
theorem compact_convergence_of_jet_rates
    {m : ℕ} {D : Set (ℝ × ℝ)} {F : ℝ → ℝ × ℝ → ℝ}
    {f : ℝ × ℝ → ℝ} {ε₀ C χ : ℝ}
    (hD : UniqueDiffOn ℝ D) (hcomp : IsCompact D)
    (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hC : 1 ≤ C) (hχ : 0 < χ)
    (hf : ContDiffOn ℝ m f D)
    (hF : ∀ ε ∈ Ioc 0 ε₀, ContDiffOn ℝ m (F ε) D)
    (hrate : ∀ ε ∈ Ioc 0 ε₀, JetDist m D (F ε) f (C*ε^χ)) :
    (∃ M > 0, ∀ δ ε : ℝ, 0 < δ → δ < ε → ε ≤ ε₀ →
      ∀ j ≤ m, ∀ p ∈ D,
      ‖iteratedFDerivWithin ℝ j (F ε) D p‖ ≤ M ∧
      ‖iteratedFDerivWithin ℝ j (F δ) D p-
        iteratedFDerivWithin ℝ j (F ε) D p‖ ≤ M*ε^χ) ∧
    (∀ j ≤ m, TendstoUniformlyOn
      (fun ε => iteratedFDerivWithin ℝ j (F ε) D)
      (iteratedFDerivWithin ℝ j f D) (𝓝[>] (0:ℝ)) D) := by
  obtain ⟨R,hR,hbound⟩ := p53gConv_compact_jet_bound m hcomp hD hf
  let K : ℝ := 2^m*C
  have hC0 : 0 ≤ C := (by norm_num : (0:ℝ) ≤ 1).trans hC
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg (by norm_num) _) hC0
  have herr (ε : ℝ) (hε : ε ∈ Ioc 0 ε₀) (j : ℕ) (hj : j ≤ m)
      (p : ℝ × ℝ) (hp : p ∈ D) :
      ‖iteratedFDerivWithin ℝ j (F ε) D p-
        iteratedFDerivWithin ℝ j f D p‖ ≤ K*ε^χ := by
    simpa only [K,mul_assoc] using p53gConv_frechet_error_of_jetDist hD
      (mul_nonneg (by linarith) (Real.rpow_nonneg hε.1.le χ))
      (hF ε hε) hf (hrate ε hε) j hj p hp
  constructor
  · let M := 1+R+2*K
    have hM : 0 < M := by dsimp [M]; linarith
    refine ⟨M,hM,?_⟩
    intro δ ε hδ hδε hε₀' j hj p hp
    have hε : ε ∈ Ioc 0 ε₀ := ⟨hδ.trans hδε,hε₀'⟩
    have hδ' : δ ∈ Ioc 0 ε₀ := ⟨hδ,hδε.le.trans hε₀'⟩
    have hpow : ε^χ ≤ 1 := Real.rpow_le_one hε.1.le (hε.2.trans hε₀1) hχ.le
    have hδpow : δ^χ ≤ ε^χ := Real.rpow_le_rpow hδ.le hδε.le hχ.le
    constructor
    · have htri := norm_le_norm_sub_add (iteratedFDerivWithin ℝ j (F ε) D p)
        (iteratedFDerivWithin ℝ j f D p)
      have hb := herr ε hε j hj p hp
      have hk := mul_le_mul_of_nonneg_left hpow hK
      dsimp only [M]
      linarith only [htri,hb,hbound j hj p hp,hk,hK]
    · have htri := norm_add_le
        (iteratedFDerivWithin ℝ j (F δ) D p-iteratedFDerivWithin ℝ j f D p)
        (iteratedFDerivWithin ℝ j f D p-iteratedFDerivWithin ℝ j (F ε) D p)
      rw [sub_add_sub_cancel] at htri
      rw [norm_sub_rev (iteratedFDerivWithin ℝ j f D p)] at htri
      have hd := herr δ hδ' j hj p hp
      have he := herr ε hε j hj p hp
      have hk := mul_le_mul_of_nonneg_left hδpow hK
      have hm : 2*K ≤ M := by dsimp [M]; linarith
      have hm' := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hε.1.le χ)
      linarith only [htri,hd,he,hk,hm']
  · intro j hj
    have hχ0 : 0 ≤ χ := hχ.le
    have hcont : ContinuousAt (fun ε : ℝ => K*ε^χ) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hχ0))
    have hzero : Tendsto (fun ε : ℝ => K*ε^χ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [Real.zero_rpow hχ.ne',mul_zero] using
        hcont.tendsto.mono_left nhdsWithin_le_nhds
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro e he
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds,
      hzero.eventually (eventually_lt_nhds he)] with ε hε hεup hsmall
    intro p hp
    rw [dist_eq_norm,norm_sub_rev]
    exact (herr ε ⟨hε,hεup.le⟩ j hj p hp).trans_lt hsmall

end CriticalCollapse.B0ChainANinth
