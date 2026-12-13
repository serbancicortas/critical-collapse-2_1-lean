module

public import CriticalCollapse.Proofs.RrChainB.CurveWeightedFluxJets

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set Filter Topology

/-- RR-64-A (C3), RR-64A-CLOSE §2.3. The unscaled chart radius
and scalar bounds give all three flux estimates on the same closed
outgoing subinterval at positive radius. -/
theorem rr64A_curveFluxFromChartJets {a b w X m A B : ℝ} {r f : ℝ → ℝ}
    (hab : a < b) (hw : w ∈ Icc a b) (hw0 : w < 0) (hX : 0 < X)
    (hr : ContDiffOn ℝ 2 r (Icc a b)) (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hpos : ∀ z ∈ Icc a b, 0 < r z) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let J := Icc a b
    let W := |w|
    let flux := fun z => Real.sqrt (r z)*derivWithin f J z
    let C := A*B+3*A^2*B+A^3*B^3
    Real.sqrt X ≤ B*Real.sqrt (r w) →
    Real.sqrt (r w) ≤ B*Real.sqrt X →
    W^(2*m) ≤ X →
    |derivWithin r J w| ≤ A*W^(2*m-1) →
    |iteratedDerivWithin 2 r J w| ≤ A*W^(2*m-2) →
    |derivWithin f J w| ≤ A*X^(-1/2:ℝ)*W^(m-1) →
    |iteratedDerivWithin 2 f J w| ≤ A*X^(-1/2:ℝ)*W^(m-2) →
    |iteratedDerivWithin 3 f J w| ≤ A*X^(-1/2:ℝ)*W^(m-3) →
    |flux w| ≤ C*W^(m-1) ∧
    |derivWithin flux J w| ≤ C*W^(m-2) ∧
    |iteratedDerivWithin 2 flux J w| ≤ C*W^(m-3) := by
  intro J W flux C hRlo hRhi hWX hR₁ hR₂ hf₁ hf₂ hf₃
  have hW : 0 < W := abs_pos.mpr hw0.ne
  have hPow (s : ℝ) (k : ℕ) : W^(s-(k:ℝ))*W^k = W^s := by
    rw [← Real.rpow_natCast,← Real.rpow_add hW,sub_add_cancel]
  have hInv : X^(-1/2:ℝ) = (Real.sqrt X)⁻¹ := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg hX.le,neg_div]
  have hRadius {z : ℝ} {k : ℕ} (H : |z| ≤ A*W^(2*m-(k:ℝ))) :
      |z| *W^k ≤ A*(W^m)^2 := calc
    _ ≤ (A*W^(2*m-(k:ℝ)))*W^k := mul_le_mul_of_nonneg_right H (by positivity)
    _ = _ := by
      rw [mul_assoc,hPow,← Real.rpow_mul_natCast hW.le]
      norm_num only [Nat.cast_ofNat, mul_comm m]
  have hScalar {z : ℝ} {k : ℕ} (H : |z| ≤ A*X^(-1/2:ℝ)*W^(m-(k:ℝ))) :
      |z| *W^k ≤ A*W^m/Real.sqrt X := calc
    _ ≤ (A*X^(-1/2:ℝ)*W^(m-(k:ℝ)))*W^k := mul_le_mul_of_nonneg_right H (by positivity)
    _ = _ := by rw [mul_assoc,hPow,hInv,div_eq_mul_inv]; ring
  exact rr64A_curveWeightedFluxWithin hab hw hw0 hX hr hf hpos hA hB hRlo hRhi hWX
    (by simpa using hRadius (k := 1) (by simpa using hR₁))
    (hRadius (k := 2) (by simpa only [Nat.cast_ofNat] using hR₂))
    (by simpa using hScalar (k := 1) (by simpa using hf₁))
    (hScalar (k := 2) (by simpa only [Nat.cast_ofNat] using hf₂))
    (hScalar (k := 3) (by simpa only [Nat.cast_ofNat] using hf₃))


/-- RR-64-A (C3). The weighted flux reads the positive-radius part
of the outgoing fibre near the matching endpoint. The centre may be
included in the original closed fibre. -/
theorem rr64A_curveFluxOnFullFibre {a a' b X m A B : ℝ} {r f : ℝ → ℝ}
    (haa : a ≤ a') (hab : a' < b) (hb : b < 0) (hX : 0 < X)
    (hr : ContDiffOn ℝ 2 r (Icc a b)) (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hpos : ∀ z ∈ Icc a' b, 0 < r z) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let J := Icc a b
    let W := |b|
    let flux := fun z => Real.sqrt (r z)*derivWithin f J z
    let C := A*B+3*A^2*B+A^3*B^3
    Real.sqrt X ≤ B*Real.sqrt (r b) →
    Real.sqrt (r b) ≤ B*Real.sqrt X →
    W^(2*m) ≤ X →
    |derivWithin r J b| ≤ A*W^(2*m-1) →
    |iteratedDerivWithin 2 r J b| ≤ A*W^(2*m-2) →
    |derivWithin f J b| ≤ A*X^(-1/2:ℝ)*W^(m-1) →
    |iteratedDerivWithin 2 f J b| ≤ A*X^(-1/2:ℝ)*W^(m-2) →
    |iteratedDerivWithin 3 f J b| ≤ A*X^(-1/2:ℝ)*W^(m-3) →
    |flux b| ≤ C*W^(m-1) ∧
    |derivWithin flux J b| ≤ C*W^(m-2) ∧
    |iteratedDerivWithin 2 flux J b| ≤ C*W^(m-3) := by
  intro J W flux C hRlo hRhi hWX hr₁ hr₂ hf₁ hf₂ hf₃
  let J' := Icc a' b
  have hsub : J' ⊆ J := Icc_subset_Icc_left haa
  have hSets : J =ᶠ[𝓝 b] J' := by
    filter_upwards [Ioi_mem_nhds hab] with z hz
    exact propext ⟨fun h => ⟨hz.le,h.2⟩,fun h => hsub h⟩
  have hDeriv {g h : ℝ → ℝ} (e : g =ᶠ[𝓝 b] h) :
      derivWithin g J =ᶠ[𝓝 b] derivWithin h J' := by
    filter_upwards [eventually_eventually_nhds.2 e,eventually_eventually_nhds.2 hSets] with z hz hs
    change g =ᶠ[𝓝 z] h at hz
    change J =ᶠ[𝓝 z] J' at hs
    rw [hz.derivWithin_eq_of_nhds,derivWithin_congr_set hs]
  have hIter {g h : ℝ → ℝ} (e : g =ᶠ[𝓝 b] h) (n : ℕ) :
      iteratedDerivWithin n g J =ᶠ[𝓝 b] iteratedDerivWithin n h J' := by
    induction n with
    | zero => simpa only [iteratedDerivWithin_zero] using e
    | succ n ih =>
      simpa only [iteratedDerivWithin_succ] using hDeriv ih
  have hEq₁ (g : ℝ → ℝ) : derivWithin g J b = derivWithin g J' b :=
    derivWithin_congr_set hSets
  have hEq (g : ℝ → ℝ) (n : ℕ) :
      iteratedDerivWithin n g J b = iteratedDerivWithin n g J' b :=
    (hIter (g := g) (h := g) (EventuallyEq.refl _ _) n).eq_of_nhds
  rw [hEq₁] at hr₁ hf₁
  rw [hEq r 2] at hr₂
  rw [hEq f 2] at hf₂
  rw [hEq f 3] at hf₃
  obtain ⟨H₁,H₂,H₃⟩ := rr64A_curveFluxFromChartJets hab (right_mem_Icc.mpr hab.le)
    hb hX (hr.mono hsub) (hf.mono hsub) hpos hA hB hRlo hRhi hWX hr₁ hr₂ hf₁ hf₂ hf₃
  let flux' := fun z => Real.sqrt (r z)*derivWithin f J' z
  have hFlux : flux =ᶠ[𝓝 b] flux' := by
    filter_upwards [hDeriv (g := f) (h := f) (EventuallyEq.refl _ _)] with z hz
    exact congrArg (fun t => Real.sqrt (r z)*t) hz
  have hValues : flux b = flux' b := hFlux.eq_of_nhds
  change |flux' b| ≤ C*W^(m-1) at H₁
  change |derivWithin flux' J' b| ≤ C*W^(m-2) at H₂
  change |iteratedDerivWithin 2 flux' J' b| ≤ C*W^(m-3) at H₃
  rw [hValues,(hDeriv hFlux).eq_of_nhds,(hIter hFlux 2).eq_of_nhds]
  exact ⟨H₁,H₂,H₃⟩

end CriticalCollapse.RrChainB
