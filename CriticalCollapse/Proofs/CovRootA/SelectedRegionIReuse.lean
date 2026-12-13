module

public import CriticalCollapse.Proofs.CovRootA.SelectedIn31
public import CriticalCollapse.Proofs.Riabc272.Uniqueness
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.CovRootA
open Set Filter Topology B0 B0x287 Elem Ria279 Riabc272 Ri211 Riasm275
open scoped ContDiff

/-- Graph node COV-RESTRICT-BG: the landed full
Region I theorem applies to the original selected fields by centre-data
uniqueness. Its cutoff and constant precede the cone and all fields. Every
source estimate, energy integral, and centre limit is transported with the
frozen within-domain derivatives. -/
theorem covRestrictBg_regionI_selectedReuse {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
    b0K n Λ * |uIn| ^ (b0c n ^ 2 + 1) < 1 →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (B0.regionI n Λ uIn) Ω2 r φ) →
    HasCenterData (B0.regionI n Λ uIn) (phiCenterLog (b0c n)) Ω2 r φ →
    let R := B0.regionI n Λ uIn
    let α := alphaC (b0c n)
    let e₁ := 1 + α / (2 * (b0c n) ^ 2) - α
    let φt : ℝ × ℝ → ℝ := fun q => φ q - garfinklePhi (b0c n) q
    let γ : ℝ × ℝ → ℝ := fun q => Ω2 q / partialV R r q
    let γG := garfinkleGamma (b0c n)
    let lΩ : ℝ × ℝ → ℝ := fun q => Real.log (Ω2 q)
    let lΩG : ℝ × ℝ → ℝ := fun q => Real.log (garfinkleOmega2 (b0c n) q)
    (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ R Ω2 r φ) ∧
      HasCenterData R (phiCenterLog (b0c n)) Ω2 r φ ∧
      (∀ p ∈ R,
        -- `prelim est I`
        |γ p - γG p| ≤ C * (|p.1| ^ ((2 - α) / 2) * |γG p|) ∧
        C⁻¹ * |γG p| ≤ |γ p| ∧ |γ p| ≤ C * |γG p| ∧
        |r p - garfinkleR p| ≤ C * (|p.1| ^ ((2 - α) / 2) * |p.2 - p.1|) ∧
        C⁻¹ * (|p.1| - |p.2|) ≤ r p ∧ r p ≤ C * (|p.1| - |p.2|) ∧
        -- `improved bound for dv r I`
        |partialV R r p - partialV R garfinkleR p| ≤ C * (r p ^ 2 * |p.1 / p.2| ^ ((b0c n) ^ 2)) ∧
        |partialV R r p - partialV R garfinkleR p| ≤ C * |p.1| ^ (2 - α) ∧
        -- `bound for du r I`, `bound for r I`
        |partialU R r p - partialU R garfinkleR p| ≤
          C * min (r p ^ 2 * |p.1 / p.2| ^ ((b0c n) ^ 2)) (r p * |p.1|) ∧
        |r p - garfinkleR p| ≤ C * min (r p ^ 3 * |p.1 / p.2| ^ ((b0c n) ^ 2)) (r p ^ 2 * |p.1|) ∧
        -- `energy estimate phi I`
        (∫ v' in p.1..p.2, partialV R φt (p.1, v') ^ 2) +
            (∫ u' in p.1..p.2, partialU R φt (u', p.2) ^ 2) ≤
          C * (r p * |p.1| ^ (2 - α + α * ((1 - (b0c n) ^ 2) / (b0c n) ^ 2))) ∧
        -- `estimates for gamma I`
        |Real.log (γ p) - Real.log (γG p)| ≤ C * |p.1| ^ (2 - α) ∧
        C⁻¹ * |p.1 / p.2| ^ ((b0c n) ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C * |p.1 / p.2| ^ ((b0c n) ^ 2) ∧
        C⁻¹ * |p.1 / p.2| ^ ((b0c n) ^ 2) ≤ γ p ∧ γ p ≤ C * |p.1 / p.2| ^ ((b0c n) ^ 2) ∧
        -- `C0 phi I`
        |φt p| ≤ C * (r p * |p.1| ^ e₁) ∧
        -- `C1 phi I`
        |partialU R φt p| ≤ C * |p.1| ^ e₁ ∧
        |partialV R φt p| ≤ C * (|p.1| ^ ((b0c n) ^ 2 + 1) * |p.2| ^ (-(b0c n) ^ 2) + |p.1| ^ e₁) ∧
        -- `C1 v lapse I`, `C1 u lapse I`
        |partialV R lΩ p - partialV R lΩG p| ≤
          C * (|p.1| ^ (3 / 2 + α / (2 * (b0c n) ^ 2) - α) / |p.2| ^ (1 / 2 : ℝ)) ∧
        |partialU R lΩ p - partialU R lΩG p| ≤ C * |p.1| ^ e₁ ∧
        -- L.1147
        |partialV R Ω2 p| ≤ C * (|p.1| ^ ((b0c n) ^ 2) * |p.2| ^ (-(b0c n) ^ 2 - 1)) ∧
        -- `C1 r I`
        |partialU R (partialV R (partialV R r)) p| ≤ C * |p.1 / p.2| ^ ((b0c n) ^ 2 + 1) ∧
        |partialU R (partialU R (partialV R r)) p| ≤ C * |p.1 / p.2| ^ ((b0c n) ^ 2) ∧
        |partialV R (partialV R r) p| ≤ C * (r p * |p.1 / p.2| ^ ((b0c n) ^ 2 + 1)) ∧
        |partialU R (partialU R r) p| ≤ C * |p.1| ∧
        -- `C0 phi I improved r`, `C1 u phi I improved r`
        |φt p| ≤ C * min (r p ^ 3 * |p.1| ^ ((b0c n) ^ 2 - 1 / 2) * |p.2| ^ (-(b0c n) ^ 2 - 1 / 2))
          (r p ^ 2 * |p.1| ^ ((b0c n) ^ 2 - 1 / 2) * |p.2| ^ (-(b0c n) ^ 2 + 1 / 2)) ∧
        |partialU R φt p| ≤ C * min (r p ^ 2 * |p.1| ^ ((b0c n) ^ 2 - 1 / 2) * |p.2| ^ (-(b0c n) ^ 2 - 1 / 2))
          (r p * |p.1| ^ ((b0c n) ^ 2 - 1 / 2) * |p.2| ^ (-(b0c n) ^ 2 + 1 / 2)) ∧
        -- `C1 v phi I improved r`
        |partialV R φt p| ≤ C * (r p ^ 2 * |p.1| ^ ((b0c n) ^ 2 - 1 / 2) * |p.2| ^ (-(b0c n) ^ 2 - 1 / 2)) ∧
        |partialU R (partialV R φt) p| ≤
          C * (r p * |p.1| ^ ((b0c n) ^ 2 - 1 / 2) * |p.2| ^ (-(b0c n) ^ 2 - 1 / 2)) ∧
        -- `C1 lapse I improved r`
        |partialV R lΩ p - partialV R lΩG p| ≤
          C * (r p * |p.1| ^ ((b0c n) ^ 2 + 1 / 2) * |p.2| ^ (-(b0c n) ^ 2 - 1 / 2)) ∧
        |Ω2 p - garfinkleOmega2 (b0c n) p| ≤
          C * (r p * |p.1| ^ (2 * (b0c n) ^ 2 + 1 / 2) * |p.2| ^ (-2 * (b0c n) ^ 2 + 1 / 2)) ∧
        -- `C2 phi I`
        |partialV R (partialV R φt) p| ≤ C * (r p * |p.1| ^ ((b0c n) ^ 2) * |p.2| ^ (-(b0c n) ^ 2 - 1)) ∧
        |partialU R (partialV R (partialV R φt)) p| ≤
          C * (|p.1| ^ ((b0c n) ^ 2) * |p.2| ^ (-(b0c n) ^ 2 - 1)) ∧
        -- `C1 u C2 v lapse I`
        |partialU R (partialV R (partialV R lΩ)) p - partialU R (partialV R (partialV R lΩG)) p| ≤
          C * (|p.1| ^ ((b0c n) ^ 2) * |p.2| ^ (-(b0c n) ^ 2 - 1)) ∧
        -- `C2v lapse I`
        |partialV R (partialV R lΩ) p - partialV R (partialV R lΩG) p + Λ / 2| ≤
          C * |p.1 / p.2| ^ ((b0c n) ^ 2 + 1) ∧
        |partialV R (partialV R Ω2) p - partialV R (partialV R (garfinkleOmega2 (b0c n))) p| ≤
          C * |p.1 / p.2| ^ (2 * (b0c n) ^ 2 + 3 / 2) ∧
        -- `C3 r I`
        |partialV R (partialV R (partialV R r)) p| ≤
          C * (|p.1| ^ ((b0c n) ^ 2 + 2) * |p.2| ^ (-(b0c n) ^ 2 - 2)) ∧
        -- `C3 phi I`
        (p.1 < p.2 →
          |partialU R (partialV R (partialV R (partialV R
              (fun q => Real.sqrt (r q) * φt q)))) p| ≤
            C * (r p ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ 2 + 1) * |p.2| ^ (-(b0c n) ^ 2 - 2))) ∧
        |partialV R (partialV R (partialV R φt)) p| ≤
          C * (|p.1| ^ ((b0c n) ^ 2 + 1) * |p.2| ^ (-(b0c n) ^ 2 - 2)) ∧
        -- `C3 lapse I`
        |partialV R (partialV R (partialV R lΩ)) p - partialV R (partialV R (partialV R lΩG)) p| ≤
          C * (|p.1| ^ ((b0c n) ^ 2 + 1) * |p.2| ^ (-(b0c n) ^ 2 - 2))) ∧
      Tendsto (fun u : ℝ => |φ (u, u)|) (𝓝[<] 0) atTop := by
  obtain ⟨U,hU,C,hC,H⟩ := mainPropositionRegionI Λ hΛ (b0c n)
    ((b0Par_c_sq_mem n hn).2 (b0Par_c_sq_mem n hn).1).1
    (b0Par_c_sq_mem n hn).1.2
  refine ⟨U,hU,C,hC,?_⟩
  intro uIn huIn hP1 Ω2 r φ hs hd
  obtain ⟨Ω0,r0,φ0,hSource⟩ := H uIn huIn
  rw [← B0in286.b0RegionI_eq_regionI hn] at hSource
  let R := B0.regionI n Λ uIn
  have hR : R = regionK (b0c n ^ 2) (b0K n Λ) uIn := by
    dsimp only [R]
    rw [B0in286.b0RegionI_eq_regionI hn,
      regionI_eq_regionK (sq_pos_of_pos (b0Par_c_pos n hn))]
    rfl
  have pos {radius : ℝ × ℝ → ℝ} {lapse scalar : ℝ × ℝ → ℝ}
      (hc : HasCenterData R (phiCenterLog (b0c n)) lapse radius scalar) :
      ∀ p ∈ R, p.1 < p.2 → 0 < radius p := by
    intro p hp hlt
    have hr := hc.1 p hp
    exact lt_of_le_of_ne hr.1 (Ne.symm (fun hz => hlt.ne (hr.2.mp hz)))
  have centre {radius : ℝ × ℝ → ℝ} {lapse scalar : ℝ × ℝ → ℝ}
      (hc : HasCenterData R (phiCenterLog (b0c n)) lapse radius scalar) :
      ∀ t, (t,t) ∈ R → radius (t,t) = 0 ∧
        partialV R radius (t,t) = 1/2 ∧ lapse (t,t) = 1 ∧
        scalar (t,t) = phiCenterLog (b0c n) t := by
    intro t ht
    have hh := hc.2 (t,t) ht rfl
    exact ⟨(hc.1 (t,t) ht).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.1⟩
  have heq : EqOn Ω0 Ω2 R ∧ EqOn r0 r R ∧ EqOn φ0 φ R := by
    have h0 := hSource.1 2 le_rfl
    have ht := hs 2 le_rfl
    have hp0 := pos hSource.2.1
    have hpt := pos hd
    have hc0 := centre hSource.2.1
    have hct := centre hd
    change IsDoubleNullSolution 2 Λ R Ω0 r0 φ0 at h0
    change IsDoubleNullSolution 2 Λ R Ω2 r φ at ht
    rw [hR] at h0 ht hp0 hpt hc0 hct ⊢
    exact riaBc_unique hΛ (b0K_pos n hΛ) h0 ht hp0 hpt hc0 hct
  obtain ⟨eΩ,er,eφ⟩ := heq
  let f0 := fun q => φ0 q - garfinklePhi (b0c n) q
  let f := fun q => φ q - garfinklePhi (b0c n) q
  have ef : EqOn f0 f R := fun p hp => by dsimp [f0,f]; rw [eφ hp]
  have el : EqOn (fun p => Real.log (Ω0 p)) (fun p => Real.log (Ω2 p)) R :=
    fun p hp => congrArg Real.log (eΩ hp)
  have es : EqOn (fun q => Real.sqrt (r0 q) * f0 q)
      (fun q => Real.sqrt (r q) * f q) R := fun p hp => by dsimp only; rw [er hp,ef hp]
  have dU {f g : ℝ × ℝ → ℝ} (e : EqOn f g R) :
      EqOn (partialU R f) (partialU R g) R := fun p hp => Calc.partialU_congr e hp
  have dV {f g : ℝ × ℝ → ℝ} (e : EqOn f g R) :
      EqOn (partialV R f) (partialV R g) R := fun p hp => Calc.partialV_congr e hp
  refine ⟨hs,hd,?_,?_⟩
  · intro p hp
    have hpR : p ∈ R := hp
    have htri : CentreExt.centreTriangle p.1 p.2 ⊆ R := by
      rw [hR] at hpR ⊢
      exact riaEs_region_triangle (sq_nonneg _) (b0K_pos n hΛ) hpR
    have hpuv : p.1 ≤ p.2 := hp.2.2.1
    have evInt : (∫ v' in p.1..p.2, partialV R f0 (p.1,v') ^ 2) =
        ∫ v' in p.1..p.2, partialV R f (p.1,v') ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hpuv] at ht
      dsimp only
      rw [dV ef (htri (show (p.1,t) ∈ CentreExt.centreTriangle p.1 p.2 from ⟨le_rfl,ht.1,ht.2⟩))]
    have euInt : (∫ u' in p.1..p.2, partialU R f0 (u',p.2) ^ 2) =
        ∫ u' in p.1..p.2, partialU R f (u',p.2) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hpuv] at ht
      dsimp only
      rw [dU ef (htri (show (t,p.2) ∈ CentreExt.centreTriangle p.1 p.2 from ⟨ht.1,ht.2,le_rfl⟩))]
    have hh := hSource.2.2.1 p hp
    dsimp only [R,f0,f] at *
    simpa only [eΩ hp,er hp,ef hp,
      (dV er) hp,(dU er) hp,(dV (dV er)) hp,(dU (dV (dV er))) hp,
      (dU (dU (dV er))) hp,(dU (dU er)) hp,(dV (dV (dV er))) hp,
      (dV eΩ) hp,(dV (dV eΩ)) hp,
      (dU el) hp,(dV el) hp,(dV (dV el)) hp,(dU (dV (dV el))) hp,
      (dV (dV (dV el))) hp,
      (dU ef) hp,(dV ef) hp,(dU (dV ef)) hp,(dV (dV ef)) hp,
      (dU (dV (dV ef))) hp,(dV (dV (dV ef))) hp,
      (dU (dV (dV (dV es)))) hp,evInt,euInt] using hh
  · apply hSource.2.2.2.congr'
    filter_upwards [Ioo_mem_nhdsLT huIn.2] with t ht
    have hm : (t,t) ∈ R := by
      rw [hR]
      exact riaSg_diagonal_mem (sq_nonneg _) (b0K_pos n hΛ) huIn.2 hP1 ⟨ht.1.le,ht.2⟩
    exact congrArg abs (eφ hm)

end CriticalCollapse.CovRootA
