module

public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapCarrier

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riia291

/-- Graph node RII-BC (RII-MAIN-GAPS §6.4): equality of the scalar
errors on a source integration region transports both actual normalized
energies between distinct ambient solution/chart carriers. The proof uses
within-domain derivative congruence and includes the collapsed corner. -/
theorem bootstrapQII_energy_congr_local {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2*n)) (hΛ : Λ < 0)
    {D₀ D₁ Q₀ Q₁ : Set (ℝ × ℝ)} {Ω₀ r₀ φ₀ a₀ Ω₁ r₁ φ₁ a₁ : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hp : p ∈ regionII c Λ uIn)
    (hψ₀ : ContDiffOn ℝ 2 (fun q => φ₀ (Eiib299.chartW n q) - a₀ (Eiib299.chartW n q)) Q₀)
    (hψ₁ : ContDiffOn ℝ 2 (fun q => φ₁ (Eiib299.chartW n q) - a₁ (Eiib299.chartW n q)) Q₁)
    (hP₀ : regionIIRect n c Λ uIn p.1 (coordV n p.2) ⊆ Q₀)
    (hP₁ : regionIIRect n c Λ uIn p.1 (coordV n p.2) ⊆ Q₁)
    (he : EqOn (fun q => φ₀ (Eiib299.chartW n q) - a₀ (Eiib299.chartW n q))
      (fun q => φ₁ (Eiib299.chartW n q) - a₁ (Eiib299.chartW n q))
        (regionIIRect n c Λ uIn p.1 (coordV n p.2))) :
    bootstrapQII n c Λ D₀ Q₀ Ω₀ r₀ φ₀ a₀ 0 p = bootstrapQII n c Λ D₁ Q₁ Ω₁ r₁ φ₁ a₁ 0 p ∧
    bootstrapQII n c Λ D₀ Q₀ Ω₀ r₀ φ₀ a₀ 1 p = bootstrapQII n c Λ D₁ Q₁ Ω₁ r₁ φ₁ a₁ 1 p := by
  obtain ⟨h00,h01⟩ := bootstrapQII_energy_eq hn hc hΛ hψ₀ hp hP₀ (D := D₀) (Ω := Ω₀) (r := r₀)
  obtain ⟨h10,h11⟩ := bootstrapQII_energy_eq hn hc hΛ hψ₁ hp hP₁ (D := D₁) (Ω := Ω₁) (r := r₁)
  rw [h00,h01,h10,h11]
  let V := coordV n p.2
  let P := regionIIRect n c Λ uIn p.1 V
  let ψ₀ := fun q => φ₀ (Eiib299.chartW n q) - a₀ (Eiib299.chartW n q)
  let ψ₁ := fun q => φ₁ (Eiib299.chartW n q) - a₁ (Eiib299.chartW n q)
  have hpP : (p.1,V) ∈ regionIIV n c Λ uIn := ⟨p,hp,rfl⟩
  have hpG := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn (p.1,V)).1 hpP
  rcases lt_or_eq_of_le hpG.2.2.1 with hnd | hdeg
  · have H := SmallB151.regionIIRect_geometry hn hc hΛ hpP hnd
    have hflux : (∫ W in coordV n (vCurve c Λ p.1)..V, partialV P ψ₀ (p.1,W)^2) =
        ∫ W in coordV n (vCurve c Λ p.1)..V, partialV P ψ₁ (p.1,W)^2 := by
      apply intervalIntegral.integral_congr
      intro W hW
      have hpW := H.2.2.2.2 p.1 (by
        rw [uIcc_of_le (Eii303.regionIIRect_endpoints_lt hn hc hΛ hpP hnd).le]
        exact ⟨le_rfl,(Eii303.regionIIRect_endpoints_lt hn hc hΛ hpP hnd).le⟩) W hW
      exact congrArg (fun x : ℝ => x^2) (partialV_congr he hpW)
    have hbulk := regionIntegral_congr_on hn hc hΛ hpP hnd
      (f := fun q => |q.1|⁻¹ * partialV P ψ₀ q^2)
      (g := fun q => |q.1|⁻¹ * partialV P ψ₁ q^2)
      (fun q hq => by dsimp only; rw [partialV_congr he hq])
    have hin : (∫ t in p.1..uCurve c Λ (-|V|^(2*n)), |t|^(c^2)*partialU P ψ₀ (t,V)^2) =
        ∫ t in p.1..uCurve c Λ (-|V|^(2*n)), |t|^(c^2)*partialU P ψ₁ (t,V)^2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      have htP := H.2.2.2.1 V (by rw [uIcc_of_le hnd.le]; exact ⟨hnd.le,le_rfl⟩) t ht
      dsimp only
      rw [partialU_congr he htP]
    exact ⟨congrArg (fun x : ℝ => |p.1|^(-delta1 n)*x) (congrArg₂ (·+·) hflux hbulk),
      congrArg (fun x : ℝ => |p.1|^(-delta2 n)*x) hin⟩
  · have h0 := regionII_energy_on_curve hn hc hΛ hpP hdeg ψ₀
    have h1 := regionII_energy_on_curve hn hc hΛ hpP hdeg ψ₁
    constructor
    · rw [h0.1,h1.1]
    · rw [h0.2,h1.2]

end CriticalCollapse.RiiOwnerA
