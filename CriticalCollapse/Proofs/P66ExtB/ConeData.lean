module

public import CriticalCollapse.Proofs.P66ExtB.ConeTransfer
public import CriticalCollapse.Proofs.P66ExtB.ConeRay

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph nodes P66-TRANS and
P:exterior-region-epsilon-proposition#cone-data-hypotheses
(P66-CLOSE §3.2–3.3; TeX L.2789–2793): the actual prescribed outgoing
scalar, log-lapse and radius satisfy all positive-cone L rows, including
the transformed Ray equation and increments. The only unproved suppliers
are the P66-JAC chart rows, P51E3 background rows and B0-EXTPOS. No
Region-II perturbed solution is an input. C_L is exactly 5 K^3 C_E. -/
theorem exteriorRegionEpsilonProposition_coneDataHypotheses_of_inputs
    {a b V₀ W β CE K κ ε shift Λ : ℝ}
    (hab : a < b) (hb : b < 0) (hV₀ : 0 < V₀) (hW : 0 < W)
    (hCE : 0 ≤ CE) (hK : 1 ≤ K) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    {Ω r φ : ℝ × ℝ → ℝ} {V : ℝ → ℝ}
    (hBackground : IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc 0 V₀) Ω r φ)
    (hPositiveSlope : ∀ p ∈ Icc a b ×ˢ Icc 0 V₀,
      0 < partialV (Icc a b ×ˢ Icc 0 V₀) r p)
    (hPureRows : ∀ v ∈ Icc 0 V₀,
      (∀ j ∈ Icc (1 : ℕ) 3,
        |iteratedDerivWithin j (fun v => φ (b,v)) (Icc 0 V₀) v| ≤ CE*|b|^((j : ℝ)*β)) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |iteratedDerivWithin j (fun v => Real.log (Ω (b,v))) (Icc 0 V₀) v| ≤ CE*|b|^((j : ℝ)*β)) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |iteratedDerivWithin j (fun v => r (b,v)) (Icc 0 V₀) v| ≤ CE*|b|^((j : ℝ)*β+1)) ∧
      κ*|b|^(β+1) ≤ derivWithin (fun v => r (b,v)) (Icc 0 V₀) v)
    (hChart : ContDiffOn ℝ 4 V (Icc 0 W) ∧ MapsTo V (Icc 0 W) (Icc 0 V₀) ∧
      ∀ w ∈ Icc 0 W,
        K⁻¹ ≤ derivWithin V (Icc 0 W) w ∧ derivWithin V (Icc 0 W) w ≤ K ∧
        |iteratedDerivWithin 2 V (Icc 0 W) w| ≤ K*|b|^β ∧
        |iteratedDerivWithin 3 V (Icc 0 W) w| ≤ K*|b|^(2*β) ∧
        iteratedDerivWithin 2 V (Icc 0 W) w =
          ε*(2-ε)*(derivWithin V (Icc 0 W) w)^2 *
            derivWithin (fun v => Real.log
              (Gt36.bondiGamma (Icc a b ×ˢ Icc 0 V₀) Ω r (b,v))) (Icc 0 V₀) (V w)) :
    let φL := fun w => (1-ε)*φ (b,V w)
    let ωL := fun w => shift+Real.log (Ω (b,V w))
    let rL := fun w => r (b,V w)
    let CL := 5*K^3*CE
    let ψ := exteriorPsi φL (fun j => iteratedDerivWithin j φL (Icc 0 W) 0)
    ContDiffOn ℝ 3 φL (Icc 0 W) ∧ ContDiffOn ℝ 3 ωL (Icc 0 W) ∧
    ContDiffOn ℝ 4 rL (Icc 0 W) ∧
    ∀ w ∈ Icc 0 W,
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j φL (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*β)) ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j ωL (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*β)) ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j rL (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*β+1)) ∧
      κ/K*|b|^(β+1) ≤ derivWithin rL (Icc 0 W) w ∧
      derivWithin rL (Icc 0 W) w ≤ K*CE*|b|^(β+1) ∧
      iteratedDerivWithin 2 rL (Icc 0 W) w =
        derivWithin ωL (Icc 0 W) w*derivWithin rL (Icc 0 W) w-
          rL w*(derivWithin φL (Icc 0 W) w)^2 ∧
      (|ψ w| ≤ CL*w^3*|b|^(3*β) ∧
        |derivWithin ψ (Icc 0 W) w| ≤ CL*w^2*|b|^(3*β) ∧
        |iteratedDerivWithin 2 ψ (Icc 0 W) w| ≤ CL*w*|b|^(3*β)) ∧
      (∀ j ≤ 1,
        |iteratedDerivWithin j ωL (Icc 0 W) w-iteratedDerivWithin j ωL (Icc 0 W) 0| ≤
          CL*w*|b|^(((j : ℝ)+1)*β)) ∧
      (∀ i ≤ 1,
        |iteratedDerivWithin (i+1) rL (Icc 0 W) w-iteratedDerivWithin (i+1) rL (Icc 0 W) 0| ≤
          CL*w*|b|^(((i : ℝ)+2)*β+1)) := by
  let S := Icc (0 : ℝ) W
  let T := Icc (0 : ℝ) V₀
  let Q := Icc a b ×ˢ T
  let f : ℝ → ℝ := fun v => φ (b,v)
  let ω : ℝ → ℝ := fun v => Real.log (Ω (b,v))
  let R : ℝ → ℝ := fun v => r (b,v)
  let t := |b|^β
  have hx : 0 < |b| := abs_pos.mpr hb.ne
  have ht : 0 ≤ t := Real.rpow_nonneg (abs_nonneg b) β
  have hK0 : 0 < K := by linarith
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc hW
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_Icc hV₀
  have slice {k : ℕ} {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ k F Q) :
      ContDiffOn ℝ k (fun v => F (b,v)) T :=
    hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hv => ⟨right_mem_Icc.mpr hab.le,hv⟩)
  have hf : ContDiffOn ℝ 3 f T := slice hBackground.2.2.2.2.1
  have hω : ContDiffOn ℝ 3 ω T := slice
    (hBackground.2.2.1.log (fun p hp => (hBackground.2.2.2.2.2.1 p hp).ne'))
  have hR : ContDiffOn ℝ 4 R T := slice hBackground.2.2.2.1
  obtain ⟨hV,hmap,hJ⟩ := hChart
  have powt (j : ℕ) : |b|^((j : ℝ)*β) = t^j := by
    dsimp only [t]
    rw [mul_comm, Real.rpow_mul_natCast hx.le]
  have powRt (j : ℕ) : |b|^((j : ℝ)*β+1) = |b| *t^j := by
    rw [Real.rpow_add hx, Real.rpow_one, powt, mul_comm]
  have hVRows (w : ℝ) (hw : w ∈ S) :
      |derivWithin V S w| ≤ K ∧
      |iteratedDerivWithin 2 V S w| ≤ K*t ∧
      |iteratedDerivWithin 3 V S w| ≤ K*t^2 := by
    obtain ⟨hL,hU,h2,h3,_⟩ := hJ w hw
    have hJpos : 0 < derivWithin V S w := (inv_pos.mpr hK0).trans_le hL
    refine ⟨by rw [abs_of_pos hJpos]; exact hU,h2,?_⟩
    simpa only [← powt 2, Nat.cast_ofNat] using h3
  have hFrows := weightedComposition_three_bounds hS hT hf (hV.of_le (by norm_num)) hmap
    hK hCE ht (fun v hv j hj => by simpa only [powt] using (hPureRows v hv).1 j hj) hVRows
  have hΩrows := weightedComposition_three_bounds hS hT hω (hV.of_le (by norm_num)) hmap
    hK hCE ht (fun v hv j hj => by simpa only [powt] using (hPureRows v hv).2.1 j hj) hVRows
  have hRrows := weightedComposition_three_bounds hS hT (hR.of_le (by norm_num))
    (hV.of_le (by norm_num)) hmap hK (show 0 ≤ CE*|b| by positivity) ht
    (fun v hv j hj => by simpa only [powRt, mul_assoc] using (hPureRows v hv).2.2.1 j hj) hVRows
  let φL := fun w => (1-ε)*f (V w)
  let ωL := fun w => shift+ω (V w)
  let rL := R ∘ V
  let CL := 5*K^3*CE
  have hCL : 0 ≤ CL := by dsimp only [CL]; positivity
  obtain ⟨hφL,hωL,hrL⟩ := coneData_contDiff hV hmap hf hω hR (ε := ε) (shift := shift)
  have hφRows (w : ℝ) (hw : w ∈ S) (j : ℕ) (hj : j ∈ Icc (1 : ℕ) 3) :
      |iteratedDerivWithin j φL S w| ≤ CL*|b|^((j : ℝ)*β) := by
    rw [iteratedDerivWithin_const_mul_field, abs_mul]
    have hεb : |1-ε| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    calc
      _ ≤ 1*(5*K^3*CE*t^j) := mul_le_mul hεb (hFrows.2 w hw j hj) (abs_nonneg _) (by positivity)
      _ = _ := by rw [powt]; ring
  have hωRows (w : ℝ) (hw : w ∈ S) (j : ℕ) (hj : j ∈ Icc (1 : ℕ) 3) :
      |iteratedDerivWithin j ωL S w| ≤ CL*|b|^((j : ℝ)*β) := by
    rw [iteratedDerivWithin_const_add (by exact hj.1)]
    simpa only [CL, powt, Function.comp_def] using hΩrows.2 w hw j hj
  have hrRows (w : ℝ) (hw : w ∈ S) (j : ℕ) (hj : j ∈ Icc (1 : ℕ) 3) :
      |iteratedDerivWithin j rL S w| ≤ CL*|b|^((j : ℝ)*β+1) := by
    rw [powRt]
    dsimp only [CL, rL]
    convert hRrows.2 w hw j hj using 1; ring
  have hRemainder := outgoingRemainderAndIncrements hW hCL hφL hωL hrL hφRows hωRows hrRows
  have hRay := coneRayV_of_solution (right_mem_Icc.mpr hab.le) hT hBackground hPositiveSlope
  dsimp only
  refine ⟨hφL,hωL,hrL,?_⟩
  intro w hw
  have hwT := hmap hw
  have dR := derivWithin_comp w (hR.differentiableOn (by norm_num) (V w) hwT)
    (hV.differentiableOn (by norm_num) w hw) hmap
  have dω := derivWithin_comp w (hω.differentiableOn (by norm_num) (V w) hwT)
    (hV.differentiableOn (by norm_num) w hw) hmap
  have df := derivWithin_comp w (hf.differentiableOn (by norm_num) (V w) hwT)
    (hV.differentiableOn (by norm_num) w hw) hmap
  have dφ : derivWithin φL S w = (1-ε)*derivWithin f T (V w)*derivWithin V S w := by
    rw [derivWithin_const_mul_field]
    change (1-ε)*derivWithin (f ∘ V) (Icc 0 W) w = _
    rw [df]
    ring
  have dωL : derivWithin ωL S w = derivWithin ω T (V w)*derivWithin V S w := by
    rw [derivWithin_const_add]
    exact dω
  have hJpos : 0 < derivWithin V S w := (inv_pos.mpr hK0).trans_le (hJ w hw).1
  have hRpos : 0 < derivWithin R T (V w) := by
    have he := GGGou2.iterate_partialV_edge hT hBackground.2.1 (right_mem_Icc.mpr hab.le)
      1 (hBackground.2.2.2.1.of_le (by norm_num)) (V w) hwT
    simp only [Function.iterate_one, iteratedDerivWithin_one] at he
    rw [← he]
    exact hPositiveSlope _ ⟨right_mem_Icc.mpr hab.le,hwT⟩
  have hslopeL : κ/K*|b|^(β+1) ≤ derivWithin rL S w := by
    rw [dR]
    calc
      _ = (κ*|b|^(β+1))*K⁻¹ := by ring
      _ ≤ derivWithin R T (V w)*derivWithin V S w :=
        mul_le_mul (hPureRows _ hwT).2.2.2 (hJ w hw).1
          (inv_nonneg.mpr hK0.le) hRpos.le
  have hslopeU : derivWithin rL S w ≤ K*CE*|b|^(β+1) := by
    rw [dR]
    have hR1 : |derivWithin R T (V w)| ≤ CE*|b|^(β+1) := by
      simpa only [iteratedDerivWithin_one, Nat.cast_one, one_mul] using
        (hPureRows _ hwT).2.2.1 1 (by constructor <;> omega)
    have hupper := mul_le_mul ((le_abs_self _).trans hR1) (hJ w hw).2.1 hJpos.le
      (show 0 ≤ CE*|b|^(β+1) by positivity)
    nlinarith [hupper]
  have hRayL : iteratedDerivWithin 2 rL S w =
      derivWithin ωL S w*derivWithin rL S w-rL w*(derivWithin φL S w)^2 := by
    rw [iteratedDerivWithin_comp_two ((hR _ hwT).of_le (by norm_num))
      ((hV w hw).of_le (by norm_num)) hT hS hw hmap, dωL,dR,dφ]
    rw [(hRay (V w) hwT).1, (hJ w hw).2.2.2.2]
    have hG := (hRay (V w) hwT).2
    change derivWithin (fun v => Real.log (Gt36.bondiGamma Q Ω r (b,v))) T (V w)*
      derivWithin R T (V w) = R (V w)*(derivWithin f T (V w))^2 at hG
    have h := transformedRayV ε (derivWithin V S w) (R (V w))
      (derivWithin R T (V w)) (iteratedDerivWithin 2 R T (V w))
      (derivWithin ω T (V w)) (derivWithin f T (V w))
      (derivWithin (fun v => Real.log (Gt36.bondiGamma Q Ω r (b,v))) T (V w))
      (hRay (V w) hwT).1 hG
    rw [(hRay (V w) hwT).1] at h
    convert h using 1 <;> dsimp only [rL, Function.comp_apply] <;> ring
  obtain ⟨hrem,hincω,hincr⟩ := hRemainder w hw
  exact ⟨hφRows w hw,hωRows w hw,hrRows w hw,hslopeL,hslopeU,hRayL,hrem,hincω,hincr⟩

end CriticalCollapse.P66ExtB
