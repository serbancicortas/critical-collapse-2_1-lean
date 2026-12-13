module

public import CriticalCollapse.Proofs.CtxHol2.GeometryHolder
public import CriticalCollapse.Proofs.CtxHol2.WaveHolder

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set ZClass Loc4b

/-- Graph node CTX-HOL: given the already
propagated first scalar pair bounds and the actual tangential geometric edge
pair bounds, geometric level-one propagation is uniform and linear. These
analytic inputs are discharged from the node data in the source-size assembly. -/
theorem ctxHol_geometry_levelOne_of_pairs (r₀ k Cφ : ℝ) (hr₀ : 0 < r₀) (hCφ : 0 ≤ Cφ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ γ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    0 ≤ γ → γ ≤ 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    let ω := fun p => Real.log (Ω2 p)
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ E : ℝ, 0 ≤ E →
    (∀ p ∈ Q, ∀ q ∈ Q, |partialU Q φ p-partialU Q φ q| ≤ Cφ*(1+E)*zDist p q^γ ∧
      |partialV Q φ p-partialV Q φ q| ≤ Cφ*(1+E)*zDist p q^γ) →
    (∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, |partialU Q ω (u,v₀)-partialU Q ω (u',v₀)| ≤ E* |u-u'| ^γ) →
    (∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, |partialV Q ω (u₀,v)-partialV Q ω (u₀,v')| ≤ E* |v-v'| ^γ) →
    (∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, |partialU Q (partialU Q r) (u,v₀)-partialU Q (partialU Q r) (u',v₀)| ≤ E* |u-u'| ^γ) →
    (∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, |partialV Q (partialV Q r) (u₀,v)-partialV Q (partialV Q r) (u₀,v')| ≤ E* |v-v'| ^γ) →
      holderSemi γ Q (partialU Q ω) ≤ ENNReal.ofReal (C*(1+E)) ∧
      holderSemi γ Q (partialV Q ω) ≤ ENNReal.ofReal (C*(1+E)) ∧
      (∀ d : Fin 2 → Bool, ∀ p ∈ Q, ∀ q ∈ Q,
        |((List.ofFn d).foldr (fun b g => pd Q b g) r) p-
          ((List.ofFn d).foldr (fun b g => pd Q b g) r) q| ≤ C*(1+E)*zDist p q^γ) := by
  obtain ⟨Mo,hMo,hO⟩ := ctxHol_omegaForcing_holder r₀ k hr₀
  obtain ⟨Mr,hMr,hR⟩ := ctxHol_radiusFirst_holder_parameters r₀ k hr₀
  let D := 1+2* |k|+2*k^2
  have hD : 0 < D := by dsimp [D]; positivity
  let Co := 1+Mo*(D+Cφ)+Mo
  have hCo : 0 < Co := by dsimp [Co]; positivity
  let Cr := 1+Mr*(D+Co)+Mr
  have hCr : 0 < Cr := by dsimp [Cr]; positivity
  let Cm := Mr*D
  have hCm : 0 < Cm := by dsimp [Cm]; positivity
  let C := 1+Co+Cr+Cm
  have hC : 0 < C := by dsimp [C]; positivity
  have hCoC : Co ≤ C := by dsimp [C]; linarith
  have hCrC : Cr ≤ C := by dsimp [C]; linarith
  have hCmC : Cm ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ
  dsimp only
  intro hsol hb E hE hφ heOU heOV heRU heRV
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let ω := fun p => Real.log (Ω2 p)
  have hk : 0 ≤ k := by have hh := hb.1; linarith
  have hrpos : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hb.2.2.1 p hp)
  have hlo := fun p hp => ctxHol_base_null_bounds hu hv hsol hb (p := p) hp
  have hlow := ctxHol_low_holder_pairs hu hv huLen hvLen hγ0 hγ1 hsol hb
  have hreg := ctxHol_forcing_regular hsol hrpos
  have heq := ctxHol_mixed_equations hsol hrpos
  have hFO := hO Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb
    (Cφ*(1+E)) (by positivity) hφ
  have hoU := ctxHol_wave_u_holder_of_forcing hu hv huLen hvLen hγ0 hγ1 hMo.le
    (by positivity : 0 ≤ Mo*(D+Cφ*(1+E))) hk hE hreg.1 hreg.2.2.1.continuousOn heq.2.1
    hFO.1 hFO.2 (fun p hp => (hlo p hp).2.2.2.1.1) heOU
  have hoV := ctxHol_wave_v_holder_of_forcing hu hv huLen hvLen hγ0 hγ1 hMo.le
    (by positivity : 0 ≤ Mo*(D+Cφ*(1+E))) hk hE hreg.1 hreg.2.2.1.continuousOn heq.2.1
    hFO.1 hFO.2 (fun p hp => (hlo p hp).2.2.2.1.2) heOV
  have hoaff : E+Mo*(D+Cφ*(1+E))+Mo ≤ Co*(1+E) := by
    have hh : 0 ≤ E*Mo*(D+1) := by positivity
    dsimp [Co]
    nlinarith only [hh]
  have hoU' := hoU.trans (ENNReal.ofReal_le_ofReal hoaff)
  have hoV' := hoV.trans (ENNReal.ofReal_le_ofReal hoaff)
  have hopU := ctxHol_pair_of_holder_bound (by positivity : 0 ≤ Co*(1+E)) hoU'
  have hopV := ctxHol_pair_of_holder_bound (by positivity : 0 ≤ Co*(1+E)) hoV'
  have hFU := hR Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb
    (partialU Q ω) (partialU Q r) (Co*(1+E)) (by positivity)
    (fun p hp => ⟨(hlo p hp).2.2.2.1.1,(hlo p hp).2.2.2.2.1.1⟩)
    (fun p hp q hq => ⟨hopU p hp q hq,(hlow p hp q hq).2.2.1⟩)
  have hFV := hR Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb
    (partialV Q ω) (partialV Q r) (Co*(1+E)) (by positivity)
    (fun p hp => ⟨(hlo p hp).2.2.2.1.2,(hlo p hp).2.2.2.2.1.2⟩)
    (fun p hp q hq => ⟨hopV p hp q hq,(hlow p hp q hq).2.2.2⟩)
  have hFUeq : EqOn (partialU Q (radiusForcing Λ Ω2 r))
      (fun p => Λ/2*Ω2 p*(partialU Q ω p*r p+partialU Q r p)) Q := fun p hp => ctxHol_radiusForcing_partialU hsol hp
  have hFVeq : EqOn (partialV Q (radiusForcing Λ Ω2 r))
      (fun p => Λ/2*Ω2 p*(partialV Q ω p*r p+partialV Q r p)) Q := fun p hp => ctxHol_radiusForcing_partialV hsol hp
  have hFUb : ∀ p ∈ Q, |partialU Q (radiusForcing Λ Ω2 r) p| ≤ Mr := by
    intro p hp; rw [hFUeq hp]; exact hFU.1 p hp
  have hFVb : ∀ p ∈ Q, |partialV Q (radiusForcing Λ Ω2 r) p| ≤ Mr := by
    intro p hp; rw [hFVeq hp]; exact hFV.1 p hp
  have hFUl : ∀ p ∈ Q, ∀ q ∈ Q, |partialU Q (radiusForcing Λ Ω2 r) p-partialU Q (radiusForcing Λ Ω2 r) q| ≤
      Mr*(D+Co*(1+E))*zDist p q^γ := by
    intro p hp q hq; rw [hFUeq hp,hFUeq hq]; exact hFU.2 p hp q hq
  have hFVl : ∀ p ∈ Q, ∀ q ∈ Q, |partialV Q (radiusForcing Λ Ω2 r) p-partialV Q (radiusForcing Λ Ω2 r) q| ≤
      Mr*(D+Co*(1+E))*zDist p q^γ := by
    intro p hp q hq; rw [hFVeq hp,hFVeq hq]; exact hFV.2 p hp q hq
  have hr2 : ContDiffOn ℝ 2 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have hru2 := Calc.contDiffOn_partialU hsol.2.1 (n := 2) hsol.2.2.2.1
  have hrv2 := Calc.contDiffOn_partialV hsol.2.1 (n := 2) hsol.2.2.2.1
  have hint := ctxHol_rectangle_closure_interior hu hv
  have hrev : EqOn (partialV Q (partialU Q r)) (radiusForcing Λ Ω2 r) Q := by
    intro p hp; rw [Calc.partialV_partialU_comm hsol.2.1 hint hr2 hp,heq.2.2 hp]
  have heRU' : EqOn (partialU Q (partialV Q (partialU Q r))) (partialU Q (radiusForcing Λ Ω2 r)) Q :=
    fun p hp => DoubleNull.partialU_congr hrev hp
  have heRV' : EqOn (partialU Q (partialV Q (partialV Q r))) (partialV Q (radiusForcing Λ Ω2 r)) Q := by
    intro p hp
    rw [← Calc.partialV_partialU_comm hsol.2.1 hint hrv2 hp]
    exact DoubleNull.partialV_congr heq.2.2 hp
  have hrU := ctxHol_wave_u_holder_of_forcing hu hv huLen hvLen hγ0 hγ1 hMr.le
    (by positivity : 0 ≤ Mr*(D+Co*(1+E))) hk hE hru2
    (Calc.contDiffOn_partialU hsol.2.1 (n := 1) hreg.2.2.2).continuousOn heRU' hFUb hFUl
    (fun p hp => (hlo p hp).2.2.2.2.2.1) heRU
  have hrV := ctxHol_wave_v_holder_of_forcing hu hv huLen hvLen hγ0 hγ1 hMr.le
    (by positivity : 0 ≤ Mr*(D+Co*(1+E))) hk hE hrv2
    (Calc.contDiffOn_partialV hsol.2.1 (n := 1) hreg.2.2.2).continuousOn heRV' hFVb hFVl
    (fun p hp => (hlo p hp).2.2.2.2.2.2.2.2) heRV
  have hraff : E+Mr*(D+Co*(1+E))+Mr ≤ Cr*(1+E) := by
    have hh : 0 ≤ E*Mr*(D+1) := by positivity
    dsimp [Cr]
    nlinarith only [hh]
  have hrUp := ctxHol_pair_of_holder_bound (by positivity : 0 ≤ Cr*(1+E))
    (hrU.trans (ENNReal.ofReal_le_ofReal hraff))
  have hrVp := ctxHol_pair_of_holder_bound (by positivity : 0 ≤ Cr*(1+E))
    (hrV.trans (ENNReal.ofReal_le_ofReal hraff))
  have hFM := hR Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb
    (fun _ => 0) r 0 le_rfl
    (fun p hp => ⟨by simpa only [abs_zero] using hk,(hlo p hp).2.1⟩)
    (fun p hp q hq => ⟨by simp,(hlow p hp q hq).1⟩)
  have hFMl : ∀ p ∈ Q, ∀ q ∈ Q, |radiusForcing Λ Ω2 r p-radiusForcing Λ Ω2 r q| ≤ Cm*zDist p q^γ := by
    intro p hp q hq
    simpa only [radiusForcing,zero_mul,zero_add,add_zero,Cm] using hFM.2 p hp q hq
  have hbig {c : ℝ} (hc : c ≤ C) : c*(1+E) ≤ C*(1+E) := mul_le_mul_of_nonneg_right hc (by positivity)
  refine ⟨hoU'.trans (ENNReal.ofReal_le_ofReal (hbig hCoC)),hoV'.trans (ENNReal.ofReal_le_ofReal (hbig hCoC)),?_⟩
  intro d p hp q hq
  have hd : 0 ≤ zDist p q^γ := Real.rpow_nonneg (zDist_nonneg _ _) _
  have huu := (hrUp p hp q hq).trans (mul_le_mul_of_nonneg_right (hbig hCrC) hd)
  have hvv := (hrVp p hp q hq).trans (mul_le_mul_of_nonneg_right (hbig hCrC) hd)
  have huv : |partialU Q (partialV Q r) p-partialU Q (partialV Q r) q| ≤ C*(1+E)*zDist p q^γ := by
    rw [heq.2.2 hp,heq.2.2 hq]
    exact (hFMl p hp q hq).trans (mul_le_mul_of_nonneg_right
      (hCmC.trans (by nlinarith [mul_nonneg hC.le hE])) hd)
  have hvu : |partialV Q (partialU Q r) p-partialV Q (partialU Q r) q| ≤ C*(1+E)*zDist p q^γ := by
    rw [hrev hp,hrev hq]
    rw [heq.2.2 hp,heq.2.2 hq] at huv
    exact huv
  cases h0 : d 0 <;> cases h1 : d 1 <;> first
    | simpa [Q,List.ofFn_succ,pd,h0,h1] using huu
    | simpa [Q,List.ofFn_succ,pd,h0,h1] using hvv
    | simpa [Q,List.ofFn_succ,pd,h0,h1] using huv
    | simpa [Q,List.ofFn_succ,pd,h0,h1] using hvu

end CriticalCollapse.CtxHol
