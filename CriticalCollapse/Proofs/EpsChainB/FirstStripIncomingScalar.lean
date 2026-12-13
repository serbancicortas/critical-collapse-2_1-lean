module

public import CriticalCollapse.Proofs.EpsChainB.RealScalarWeight
public import CriticalCollapse.Proofs.RiiOwnerB.IncomingAsymptotic
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarEnergy

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set MeasureTheory NCData DoubleNull

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §4.1 (B1-phi): on the literal power-chart first strip, the A1
outgoing flux, approximate scalar bound, C0 radius rows and incoming trace
imply the incoming scalar asymptotic. The asymptotic coefficient is chosen
before epsilon and the cone endpoints. -/
theorem firstStripPower_incomingScalar_uniform
    (c Λ F G M T : ℝ) (hΛ : Λ < 0) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hM : 0 ≤ M) (hT : 0 ≤ T) :
    ∃ B > 0, ∀ eps : ℝ,
      let a := (cEps c eps)^2
      let m := 1/(2*(1-a))
      let _β := 2-a*(a+1)
      let δ := 2+(4*m-1)/(8*m^2)
      3/4 ≤ a → a < 1 → ∀ uIn uE : ℝ,
      -1 ≤ uIn → uIn < uE → uE < 0 → ∀ O R Φ Φa : ℝ × ℝ → ℝ,
      let E := (fun z : ℝ × ℝ => (z.1,negativePowerChart (1-a) z.2)) ''
        {z : ℝ × ℝ | z ∈ regionIIEps uIn uE c Λ eps ∧ z.2 ≤ vCurveEps c Λ eps uE}
      let curve := fun u => negativePowerChart (1-a) (vCurveEps c Λ eps u)
      IsDoubleNullSolution 2 Λ E O R Φ → ContinuousOn (partialV E Φa) E →
      (∀ q ∈ E, |q.1|/4 ≤ R q ∧ R q ≤ |q.1| ∧
        |R q-|q.1|/2| ≤ M*|q.1|^(a+2) ∧ |partialU E R q| ≤ 1) →
      (∀ q ∈ E, |partialV E Φa q| ≤ G*(|q.2|^(m-1)*|q.1|^(-(1/2):ℝ))) →
      (∀ q ∈ E, (∫ V in curve q.1..q.2,
        (partialV E Φ (q.1,V)-partialV E Φa (q.1,V))^2) ≤ F*|q.1|^δ) →
      (∀ u ∈ Icc uIn uE,
        |partialU E Φ (u,curve u)-cEps c eps / (|u|)| ≤ T*|u|^(1-a*(a+1))) →
      ∀ q ∈ E, |partialU E Φ q-cEps c eps / (|q.1|)| ≤ B*|q.1|^(1-a*(a+1)) := by
  let H := max 1 (|Λ|^2)
  let J := G*H
  let L := 2*F+2*J^2*H
  let S := Real.sqrt H*Real.sqrt L
  let B := 2*(S+T+2*M)+1
  have hH : 0 ≤ H := zero_le_one.trans (le_max_left _ _)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hS : 0 ≤ S := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hB : 0 < B := by dsimp [B]; linarith
  refine ⟨B,hB,?_⟩
  intro eps a m β δ ha ha1 uIn uE huIn hu huE O R Φ Φa E curve hsol hΦa hR happrox
    hflux htrace q hq
  have hc : cEps c eps ≠ 0 := by
    intro hz
    have : (3/4:ℝ) ≤ 0 := by simpa [a,hz] using ha
    norm_num at this
  have hc1 : |cEps c eps| ≤ 1 := by
    apply abs_le.mpr
    dsimp [a] at ha1
    constructor <;> nlinarith
  have ha0 : 0 ≤ a := by linarith
  have hβ : 0 < β := by
    dsimp [β]
    nlinarith only [mul_pos (sub_pos.mpr ha1) (show 0 < a+2 by linarith)]
  have hβ1 : β ≤ 1 := by
    dsimp [β]
    nlinarith only [mul_nonneg (show 0 ≤ a-3/4 by linarith) (show 0 ≤ a+7/4 by linarith)]
  have hm : 1 ≤ m := (le_div_iff₀ (show 0 < 2*(1-a) by linarith)).mpr (by linarith)
  have hδ : β ≤ δ := hβ1.trans (by
    dsimp [δ]
    have hd : 0 ≤ (4*m-1)/(8*m^2) := div_nonneg (by linarith) (by positivity)
    linarith)
  let K := (curveCoeffEps c Λ eps)^(1-a)
  let D := {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧ -(K*|z.1|^β) ≤ z.2 ∧
    z.2 ≤ -(K*|uE|^β)}
  have hD : E = D := firstStripPower_eq_realFirstStrip hΛ hc ha1 huE
  have hqD : q ∈ D := hD ▸ hq
  obtain ⟨hK,hKH⟩ := firstStripPower_coefficient_uniform hΛ ha ha1
  have hcl : E ⊆ closure (interior E) := by
    rw [hD]
    exact (realFirstStrip_calculus hu huE hK hβ hβ1).2.2.2
  let b := curve q.1
  have hb : b = -(K*|q.1|^β) := firstStripPower_matchingCurve hΛ hc q.1
  obtain ⟨hbq,hsegD,hlen⟩ := realFirstStrip_vertical huE hK hqD
  rw [← hb] at hbq hsegD hlen
  have hseg : MapsTo (fun V : ℝ => (q.1,V)) (Icc b q.2) E := by
    rw [hD]
    exact hsegD
  have hbc : (q.1,b) ∈ E := hseg ⟨le_rfl,hbq⟩
  have hq0 : q.1 < 0 := hqD.2.1.trans_lt huE
  have hX : 0 < |q.1| := abs_pos.mpr hq0.ne
  have hX1 : |q.1| ≤ 1 := by rw [abs_of_neg hq0]; linarith [hqD.1]
  have hlength : q.2-b ≤ H*|q.1|^β := by
    rw [abs_of_nonneg (sub_nonneg.mpr hbq)] at hlen
    exact hlen.trans (mul_le_mul_of_nonneg_right hKH (by positivity))
  let f := fun V => partialV E Φ (q.1,V)
  let g := fun V => partialV E Φa (q.1,V)
  have hline : ContinuousOn (fun V : ℝ => (q.1,V)) (Icc b q.2) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hf : ContinuousOn f (Icc b q.2) :=
    (contDiffOn_partialV (n := 1) hsol.2.2.2.2.1 hsol.2.1).continuousOn.comp hline hseg
  have hg : ContinuousOn g (Icc b q.2) := hΦa.comp hline hseg
  have hGJ (V : ℝ) (hV : V ∈ Icc b q.2) : |g V| ≤ J := by
    have hw := firstStripPower_scalarWeight_uniform hΛ ha ha1 huIn huE (hseg hV)
    exact (happrox _ (hseg hV)).trans (mul_le_mul_of_nonneg_left hw hG)
  have henergy : (∫ V in b..q.2, f V^2) ≤ L*|q.1|^β := by
    have hi := (((hf.sub hg).pow 2).const_mul 2).intervalIntegrable_of_Icc (μ := volume) hbq
    have hmI := intervalIntegral.integral_mono_on hbq ((hf.pow 2).intervalIntegrable_of_Icc hbq)
      (hi.add (intervalIntegrable_const (c := 2*J^2))) (by
        intro V hV
        have hsq := (sq_le_sq₀ (abs_nonneg (g V)) (mul_nonneg hG hH)).mpr (hGJ V hV)
        rw [sq_abs] at hsq
        change f V^2 ≤ 2*(f V-g V)^2+2*J^2
        nlinarith only [hsq,sq_nonneg (f V-2*g V)])
    rw [intervalIntegral.integral_add hi intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at hmI
    have hflux' : (∫ V in b..q.2, (f V-g V)^2) ≤ F*|q.1|^β :=
      (hflux q hq).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hX hX1 hδ) hF)
    calc
      _ ≤ 2*(∫ V in b..q.2, (f V-g V)^2)+(q.2-b)*(2*J^2) := hmI
      _ ≤ 2*(F*|q.1|^β)+(H*|q.1|^β)*(2*J^2) := add_le_add
        (mul_le_mul_of_nonneg_left hflux' (by norm_num))
        (mul_le_mul_of_nonneg_right hlength (by positivity))
      _ = _ := by dsimp [L]; ring
  have hosc := RiiOwnerB.incomingScalar_energy_oscillation hsol hbq hX
    (fun V hV => hseg hV) (fun V hV => hcl (hseg hV))
    (fun V hV => (hR _ (hseg hV)).1) (fun V hV => (hR _ (hseg hV)).2.2.2) henergy
  rw [Prod.eta q] at hosc
  have hosc' := RiiOwnerB.incoming_energy_power hX hH hL hlength hosc
  have hdiff : |R (q.1,b)-R q| ≤ 2*M*|q.1|^(a+2) := by
    have hh := abs_sub_le (R (q.1,b)) (|q.1|/2) (R q)
    rw [abs_sub_comm (|q.1|/2) (R q)] at hh
    exact hh.trans (by linarith only [(hR _ hbc).2.2.1,(hR q hq).2.2.1])
  have ht := htrace q.1 ⟨hqD.1,hqD.2.1⟩
  have he : β-1 = 1-a*(a+1) := by dsimp [β]; ring
  have ht' : |partialU E Φ (q.1,b)-cEps c eps / (|q.1|)| ≤ T*|q.1|^(β-1) := by
    rw [he]
    exact ht
  have hh := RiiOwnerB.incoming_asymptotic_from_weighted hX hX1 ha0 hβ1 hc1
    (hR _ hbc).1 (hR q hq).1 (hR _ hbc).2.1 hS hT hM hdiff ht' hosc'
  rw [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity))

end CriticalCollapse.EpsChainB
