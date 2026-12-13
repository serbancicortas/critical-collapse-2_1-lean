module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripEnergyBulkAssembly
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPastEnergyIdentities
public import CriticalCollapse.Proofs.Prio12.FirstStripWeakEnergyInputs

@[expose] public section

namespace CriticalCollapse.Prio12
open Set MeasureTheory DoubleNull EpsChainB

/-- RR-64-B1, RR64B-CLOSE §§3.2–3.4. The two exact scalar energy
identities on a past-stable covered portion of the power chart give
half-size normalized energies, including the outgoing damped bulk.
All coefficient, residual and matching estimates are local to the
curved past or its boundary. -/
theorem rr64b1_pastEnergyImprovement
    (n Kmax C : ℝ) (hn : 4 ≤ n) (hKmax : 1 ≤ Kmax) (hC : 0 ≤ C) :
    ∃ U > 0, ∀ {m K κ uIn t : ℝ}, n-0.02 ≤ m → m ≤ n → 0 < K → K ≤ Kmax →
      t < 0 → 0 ≤ κ → κ ≤ C → 2*m ≤ C →
      let a := RiiEps.squareParameter m
      let α := RiiEps.alphaParameter m
      let β := 2-α
      let δ₁ := RiiEps.energyOne m
      let δ₂ := RiiEps.energyTwo m
      let VC := fun u : ℝ => -(K*|u|^β)
      let uC := fun W : ℝ => -(|W|/K)^(1/β)
      let E := {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ VC t}
      ∀ {T L : Set (ℝ × ℝ)} {ψ Φ R S F : ℝ × ℝ → ℝ},
      let f := partialU T ψ
      let g := partialV T ψ
      let fa := partialU T Φ
      let ga := partialV T Φ
      let B := fun q : ℝ × ℝ => |q.1|⁻¹*(2*m*|q.2|^(2*m-1))+κ*|q.1|^(a+1)
      let G := fun q => -(F q+R q*(g q+ga q)+S q*(f q+fa q))
      let Q := fun p : ℝ × ℝ =>
        {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2}
      T ⊆ E → UniqueDiffOn ℝ T → T ⊆ closure (interior T) →
      (∀ p ∈ T, Q p ⊆ T) →
      L ⊆ T → (∀ p ∈ L, Q p ⊆ L) →
      ContDiffOn ℝ 2 ψ T → ContDiffOn ℝ 2 Φ T →
      (∀ p ∈ T, 2*partialU T g p-|p.1|⁻¹*g p+B p*f p = G p) →
      (∀ p ∈ L,
        (∫ W in VC p.1..p.2, (g (p.1,W))^2) +
          (∫ q in Q p, |q.1|⁻¹*(g q)^2 ∂(volume.prod volume)) ≤ |p.1|^δ₁ ∧
        (∫ x in p.1..uC p.2, |x|^a*(f (x,p.2))^2) ≤ |p.1|^δ₂) →
      ∀ p ∈ L, |p.1| ≤ U →
      ContinuousOn R (Q p) → ContinuousOn S (Q p) → ContinuousOn F (Q p) →
      (∀ q ∈ Q p, |fa q| ≤ C*|q.1|⁻¹ ∧
        |ga q| ≤ C*(|q.1|^(-(1/2:ℝ))*|q.2|^(m-1)) ∧
        |R q| ≤ C*|q.1|^a ∧
        |S q| ≤ C*(|q.1|^(1-α)*(|q.2|^(2*m-1)+|q.1|^(a+2)))) →
      (∫ q in Q p, |F q*g q| ∂(volume.prod volume)) ≤ C*|p.1|^(δ₁/2+1+(4*m-1)/(8*m^2)) →
      (∫ q in Q p, |q.1|^a*|F q*f q| ∂(volume.prod volume)) ≤ C*|p.1|^(δ₂/2+a+2-α) →
      (∫ W in VC p.1..p.2, (g (uC W,W))^2) ≤ C*|p.1|^(2+(4*m-1)/(4*m^2)) →
      (∫ u in p.1..uC p.2, |u|^a*(f (u,VC u))^2) ≤ C*|p.1|^((5*m-1)/(2*m^2)) →
      (∫ W in VC p.1..p.2, (g (p.1,W))^2) +
        (∫ q in Q p, |q.1|⁻¹*(g q)^2 ∂(volume.prod volume)) ≤ (1/2)*|p.1|^δ₁ ∧
      (∫ x in p.1..uC p.2, |x|^a*(f (x,p.2))^2) ≤ (1/2)*|p.1|^δ₂ := by
  obtain ⟨U,hU,H⟩ := realFirstStrip_scalarEnergyImprovement n Kmax C hn hKmax hC
  refine ⟨U,hU,?_⟩
  intro m K κ uIn t hml hmn hK hKK ht hκ hκC hmC a α β δ₁ δ₂ VC uC E T L ψ Φ R S F
    f g fa ga B G Q hTE hT hCl hPast hLT hPastL hψ hΦ hWave hEnergy p hpL hpU hR hS hF
    hCoeff hRes₁ hRes₂ hFlux₁ hFlux₂
  have hm := RiiEps.real_parameter_lower hn hml
  have hm₀ : 0 < m := by linarith only [hm]
  have ha₀ : 0 ≤ a := by
    change 0 ≤ 1-1/(2*m)
    have h := (div_le_iff₀ (show 0 < 2*m by positivity)).mpr (show (1:ℝ) ≤ 1*(2*m) by linarith only [hm])
    linarith only [h]
  have ha₁ : a < 1 := by
    change 1-1/(2*m) < 1
    linarith only [one_div_pos.mpr (show 0 < 2*m by positivity)]
  have hβ : 0 < β := by
    change 0 < 2-a*(a+1)
    nlinarith only [mul_pos (sub_pos.mpr ha₁) (show 0 < a+2 by linarith only [ha₀])]
  have hp := hLT hpL
  have hpE := hTE hp
  have hQT := hPast p hp
  have hf := (contDiffOn_partialU (n := 1) hψ hT).continuousOn
  have hg := (contDiffOn_partialV (n := 1) hψ hT).continuousOn
  have hfa := (contDiffOn_partialU (n := 1) hΦ hT).continuousOn
  have hga := (contDiffOn_partialV (n := 1) hΦ hT).continuousOn
  obtain ⟨hBoot₁,hBoot₂⟩ :=
    rr64b1_weakEnergyInputs ht hK hβ (hLT.trans hTE) hPastL hEnergy p hpL
  rw [Measure.volume_eq_prod] at hBoot₁
  have hseg {x W : ℝ} (hx : (x,W) ∈ T) :
      uC W ∈ Icc x t ∧ ∀ s ∈ uIcc x (uC W), (s,W) ∈ T := by
    obtain ⟨s,⟨hs,he⟩,_⟩ := realFirstStrip_matchingPoint ht hK hβ (hTE hx)
    have hs' : uC W = s := strip2B_realFirstStripMatchingTime hK hβ (hs.2.trans_lt ht) he
    refine ⟨hs' ▸ hs,?_⟩
    intro u hu
    have hu' : u ∈ Icc x s := by simpa only [hs',uIcc_of_le hs.1] using hu
    have hrow := (realFirstStrip_horizontal ht hK hβ (hTE hx) hs he).2 u hu'
    exact hPast (x,W) hx ⟨hs' ▸ hu',hrow.2.2.1,le_rfl⟩
  have hout : ∀ W ∈ uIcc (VC p.1) p.2, (p.1,W) ∈ T := by
    intro W hW
    rw [uIcc_of_le hpE.2.2.1] at hW
    exact hQT ⟨⟨le_rfl,(hseg hp).1.1⟩,hW.1,hW.2⟩
  have houtC : ∀ W ∈ uIcc (VC p.1) p.2, (uC W,W) ∈ T :=
    fun W hW => (hseg (hout W hW)).2 _ right_mem_uIcc
  have hin : ∀ u ∈ uIcc p.1 (uC p.2), (u,p.2) ∈ T := (hseg hp).2
  have hinC : ∀ u ∈ uIcc p.1 (uC p.2), (u,VC u) ∈ T := by
    intro u hu
    have hv := (hTE (hin u hu)).2.2.1
    exact hQT ⟨uIcc_of_le (hseg hp).1.1 ▸ hu,le_rfl,hv⟩
  have huC : Continuous uC :=
    ((continuous_abs.div_const K).rpow_const (fun _ => Or.inr (by positivity))).neg
  have hVC : Continuous VC :=
    ((Real.continuous_rpow_const hβ.le).comp continuous_abs).const_mul K |>.neg
  have hPow : ContinuousOn (fun q : ℝ × ℝ => |q.1|^a) T :=
    continuousOn_fst.abs.rpow_const (fun q hq =>
      Or.inl (abs_ne_zero.mpr ((hTE hq).2.1.trans_lt ht).ne))
  have ho₁ : IntervalIntegrable (fun W => (g (p.1,W))^2) volume (VC p.1) p.2 :=
    ((hg.pow 2).comp (continuous_const.prodMk continuous_id).continuousOn hout).intervalIntegrable
  have ho₂ : IntervalIntegrable (fun W => (g (uC W,W))^2) volume (VC p.1) p.2 :=
    ((hg.pow 2).comp (huC.prodMk continuous_id).continuousOn houtC).intervalIntegrable
  have hi₁ : IntervalIntegrable (fun u => |u|^a*(f (u,p.2))^2) volume p.1 (uC p.2) :=
    ((hPow.mul (hf.pow 2)).comp (continuous_id.prodMk continuous_const).continuousOn hin).intervalIntegrable
  have hi₂ : IntervalIntegrable (fun u => |u|^a*(f (u,VC u))^2) volume p.1 (uC p.2) :=
    ((hPow.mul (hf.pow 2)).comp (continuous_id.prodMk hVC).continuousOn hinC).intervalIntegrable
  obtain ⟨hId₁,hId₂⟩ := firstStrip_pastEnergyIdentities ht hK hβ
    (m := m) (a := a) (κ := κ) hTE hT hCl hPast hψ hWave p hp
  refine H hml hmn hK hKK ht hκ hκC hmC p hpE hpU f g fa ga R S F
    (hf.mono hQT) (hg.mono hQT) (hfa.mono hQT) (hga.mono hQT) hR hS hF hCoeff
    hBoot₁ hBoot₂ hRes₁ hRes₂ _ _ _ _ hFlux₁ hFlux₂ ?_ ?_
  · rw [← intervalIntegral.integral_sub ho₁ ho₂]
    refine hId₁.trans ?_
    apply intervalIntegral.integral_congr
    intro W _
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only [G]
    ring
  · rw [← intervalIntegral.integral_sub hi₁ hi₂]
    simp only [mul_sub] at hId₂
    refine hId₂.trans ?_
    apply intervalIntegral.integral_congr
    intro u _
    apply intervalIntegral.integral_congr
    intro W _
    dsimp only [G]
    ring

end CriticalCollapse.Prio12
