module

public import CriticalCollapse.Proofs.Ri211.PointStep
public import CriticalCollapse.Proofs.Ri211.EnergySupremum

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191

/-- Graph node RIA-ES: the source energy bound on a
b-past Region I development, with its explicit `C₀` and `C_E` constants.
The derivatives and regularity are within the solution domain. -/
theorem riaEs {G : Set (ℝ × ℝ)} {Λ c K uIn : ℝ} (C₀ : ℝ)
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K)
    (huIn : uIn < 0) (huIn1 : |uIn| ≤ 1) (hC : 1 ≤ C₀)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hdata : HasCenterData G (phiCenterLog c) Ω r φ)
    (hregion : G ⊆ regionK (c^2) K uIn)
    (hpast : ∀ p ∈ G, centreTriangle p.1 p.2 ⊆ G) :
    let δ₁ := (1-c^2)*(3+2*c^2)/2
    let L := Real.sqrt (max 0 (Real.log (1/K)))+Real.sqrt (16/(7*Real.exp 1))
    C₀*epsilonK (c^2) K uIn ≤ 1/64 →
    (∀ p ∈ G, |partialV G r p-1/2| ≤ C₀*(r p)^2*(|p.1|/|p.2|)^(c^2)) →
    (∀ p ∈ G, |partialU G r p+1/2| ≤
      C₀*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|)) →
    (∀ p ∈ G, |r p-radius p| ≤
      C₀*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|)) →
    ∀ p ∈ G, energy G (fun q => φ q-phi c q) p ≤
      4*C₀^2*(20*K^(1/2-c^2)+8*L)^2*(r p*|p.1|^(2*δ₁)) := by
  intro δ₁ L hsmall hp hq hrr p hpG
  have hR := hregion hpG
  have hu : p.1 < 0 := hR.2.1
  have hv : p.2 < 0 := hR.2.2.2.trans_lt (neg_neg_of_pos
    (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _)))
  have hle : p.1 ≤ p.2 := hR.2.2.1
  by_cases he : p.1 = p.2
  · have hpC : p = (p.1,p.1) := Prod.ext rfl he.symm
    have hr0 : r p = 0 := (hdata.1 p hpG).2.mpr he
    rw [hpC]
    rw [hpC] at hr0
    simp [energy,hr0]
  · have hlt : p.1 < p.2 := lt_of_le_of_ne hle he
    have hD0 : G ⊆ D0 := by
      intro q hqG
      have hh := hregion hqG
      exact ⟨hh.2.2.1,hh.2.2.2.trans_lt (neg_neg_of_pos
        (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hh.2.1.ne) _)))⟩
    let f := fun q => φ q-phi c q
    let M := sSup (energyRatios G f r (2*δ₁) p.1 p.2)
    let B := C₀*(20*K^(1/2-c^2)+8*L)
    have hδ : 0 ≤ 2*δ₁ := by
      have hh := (riaEs_exponent_margins hc hc1).1
      dsimp [δ₁]; positivity
    have hB : 0 ≤ B := by dsimp [B,L]; positivity
    have hcontrol := riaEs_supremum_control hlt hv hδ hs hΛ.le hdata hD0 (hpast p hpG)
    have hM : 0 ≤ M := hcontrol.1
    have hStep : ∀ q ∈ centreTriangle p.1 p.2, q.1 < q.2 →
        energy G f q ≤ ((3/8)*M+B*Real.sqrt M)*(r q*|q.1|^(2*δ₁)) := by
      intro q hqT hqLt
      have hqG : q ∈ G := hpast p hpG hqT
      have hsub : centreTriangle q.1 q.2 ⊆ centreTriangle p.1 p.2 := by
        intro x hx
        exact ⟨hqT.1.trans hx.1,hx.2.1,hx.2.2.trans hqT.2.2⟩
      have hE : ∀ x ∈ centreTriangle q.1 q.2,
          energy G f x ≤ M*(r x*|x.1|^(2*δ₁)) :=
        fun x hx => hcontrol.2 x (hsub hx)
      exact riaEs_point_step hΛ hc hc1 hK huIn huIn1 hC hM hsmall hs hdata
        hregion hpast hp hq hrr hqLt hqG hE
    have hh := riaEs_absorb_supremum hlt hv hδ hB hs hΛ.le hdata hD0
      (hpast p hpG) hStep
    change energy G f p ≤ 4*B^2*(r p*|p.1|^(2*δ₁)) at hh
    calc
      energy G (fun q => φ q-phi c q) p ≤ 4*B^2*(r p*|p.1|^(2*δ₁)) := hh
      _ = 4*C₀^2*(20*K^(1/2-c^2)+8*L)^2*(r p*|p.1|^(2*δ₁)) := by
        dsimp [B]
        ring

/-- Graph node RIA-ES: specialize the energy
supremum estimate to the explicit Region I constant of §5.3. -/
theorem riaEs_explicitC0 {G : Set (ℝ × ℝ)} {Λ c K uIn : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K)
    (huIn : uIn < 0) (huIn1 : |uIn| ≤ 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hdata : HasCenterData G (phiCenterLog c) Ω r φ)
    (hregion : G ⊆ regionK (c^2) K uIn)
    (hpast : ∀ p ∈ G, centreTriangle p.1 p.2 ⊆ G) :
    let C₀ := max 1 (180*|Λ|/(1-c^2))
    let δ₁ := (1-c^2)*(3+2*c^2)/2
    let L := Real.sqrt (max 0 (Real.log (1/K)))+Real.sqrt (16/(7*Real.exp 1))
    C₀*epsilonK (c^2) K uIn ≤ 1/64 →
    (∀ p ∈ G, |partialV G r p-1/2| ≤ C₀*(r p)^2*(|p.1|/|p.2|)^(c^2)) →
    (∀ p ∈ G, |partialU G r p+1/2| ≤
      C₀*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|)) →
    (∀ p ∈ G, |r p-radius p| ≤
      C₀*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|)) →
    ∀ p ∈ G, energy G (fun q => φ q-phi c q) p ≤
      4*C₀^2*(20*K^(1/2-c^2)+8*L)^2*(r p*|p.1|^(2*δ₁)) := by
  intro C₀ δ₁ L hsmall hp hq hrr
  exact riaEs C₀ hΛ hc hc1 hK huIn huIn1 (le_max_left 1 _)
    hs hdata hregion hpast hsmall hp hq hrr

end CriticalCollapse.Ri211
