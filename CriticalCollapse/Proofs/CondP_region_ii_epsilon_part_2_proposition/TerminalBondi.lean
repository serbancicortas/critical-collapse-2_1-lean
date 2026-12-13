module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.TerminalScalar
public import CriticalCollapse.Proofs.RiiEps.FirstStripBondiOperators

@[expose] public section

namespace CriticalCollapse.Cond

open Set BdFam BdBondi DoubleNull GammaCe Gt36

/-- On the terminal cone the prescribed traces determine all three lapse
jets and the two positive gammabar jets from the background radius and
scalar jets. The identities hold at the seam endpoint. -/
theorem regionIIEpsilonPart2_terminalBondi
    {DB D₂ : Set (ℝ × ℝ)} {Λ t a b ε c : ℝ} (hab : a < b) (ht : t ≠ 0)
    {Ωb rb φb Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ} {χ χi : ℝ → ℝ}
    (hBg : IsDoubleNullSolution 3 Λ DB Ωb rb φb)
    (hSol : IsDoubleNullSolution 3 Λ D₂ Ω₂ r₂ φ₂)
    (hClB : DB ⊆ closure (interior DB))
    (hCl₂ : D₂ ⊆ closure (interior D₂))
    (hPosB : ∀ p ∈ DB, 0 < partialV DB rb p)
    (hPos₂ : ∀ p ∈ D₂, 0 < partialV D₂ r₂ p)
    (hχ : IsIncrDiffeoOn 4 χ χi (Icc a b) (Icc (χ a) (χ b)))
    (hConeB : ∀ v ∈ Icc a b, (t,v) ∈ DB)
    (hCone₂ : ∀ w ∈ Icc (χ a) (χ b), (t,w) ∈ D₂)
    (hTrace : ∀ v ∈ Icc a b, r₂ (t,χ v) = rb (t,v) ∧
      φ₂ (t,χ v) = (1-ε)*φb (t,v) ∧
      Ω₂ (t,χ v) = |t|^(-(ε*c^2*(2-ε)))*Ωb (t,v))
    (hJac : ∀ v ∈ Icc a b, derivWithin χ (Icc a b) v =
      (2*|t|^(c^2)/bondiGamma DB Ωb rb (t,v))^(ε*(2-ε))) :
    ∀ v ∈ Icc a b, rb (t,v) ≠ 0 →
      let p := (t,v)
      let p₂ := (t,χ v)
      let R := radial DB rb
      let R₂ := radial D₂ r₂
      let G := bondiGamma DB Ωb rb
      let G₂ := bondiGamma D₂ Ω₂ r₂
      let σ := (1-ε)^2
      let m := (2/G p)^(ε*(2-ε))
      G₂ p₂ = m*G p ∧
      R₂ G₂ p₂ = m*σ*R G p ∧
      R₂ (R₂ G₂) p₂ = m*σ*(R (R G) p + (σ-1)*G p*rb p^2*(R φb p)^4) ∧
      R₂ (bondiGammabar D₂ r₂) p₂ = m*R (bondiGammabar DB rb) p ∧
      R₂ (R₂ (bondiGammabar D₂ r₂)) p₂ =
        m*(σ*R (R (bondiGammabar DB rb)) p - Λ*(1-σ)*G p) := by
  intro v hv hr p p₂ R R₂ G G₂ σ m
  have hp := hConeB v hv
  have hp₂ := hCone₂ (χ v) (hχ.mapsTo hv)
  have hTr r (hx : r ∈ Icc a b) := (hTrace r hx).1
  have hDrB := trace_hasDerivWithinAt hConeB
    (hBg.2.2.2.1.differentiableOn (by norm_num) _ hp)
  have hDr₂ := trace_hasDerivWithinAt hCone₂
    (hSol.2.2.2.1.differentiableOn (by norm_num) _ hp₂)
  have hSlope : partialV D₂ r₂ p₂ * derivWithin χ (Icc a b) v = partialV DB rb p :=
    (uniqueDiffOn_Icc hab v hv).eq_deriv _
      (hDr₂.comp v (hχ.hasDerivWithinAt (by norm_num) hv) hχ.mapsTo)
      (hDrB.congr_of_mem hTr hv)
  have hJ : derivWithin χ (Icc a b) v ≠ 0 := (hχ.derivWithin_pos (by norm_num) hv).ne'
  have hRt : r₂ p₂ = rb p := (hTrace v hv).1
  have hG : 0 < G p := div_pos (hBg.2.2.2.2.2.1 p hp) (hPosB p hp)
  have hδ : -(ε*c^2*(2-ε)) + c^2*(ε*(2-ε)) = 0 := by ring
  have hScale : |t|^(-(ε*c^2*(2-ε))) * derivWithin χ (Icc a b) v = m := by
    rw [hJac v hv, show 2*|t|^(c^2)/G p = (2/G p)*|t|^(c^2) by ring,
      Real.mul_rpow (by positivity : 0 ≤ 2/G p) (by positivity), mul_left_comm,
      ← Real.rpow_mul (abs_nonneg t), ← Real.rpow_add (abs_pos.mpr ht), hδ, Real.rpow_zero, mul_one]
  have hGTrace : G₂ p₂ = m*G p := by
    change Ω₂ p₂ / partialV D₂ r₂ p₂ = _
    rw [← mul_div_mul_right _ _ hJ, hSlope, (hTrace v hv).2.2]
    change (|t|^(-(ε*c^2*(2-ε)))*Ωb p)*derivWithin χ (Icc a b) v /
      partialV DB rb p = m*G p
    rw [mul_right_comm, hScale, mul_div_assoc]
    rfl
  have hScalar := regionIIEpsilonPart2_terminalScalar hab hBg hSol hPosB hPos₂ hχ hConeB hCone₂
    (fun z hz => ⟨(hTrace z hz).1, (hTrace z hz).2.1⟩) v hv
  have hS₁ : R₂ φ₂ p₂ = (1-ε)*R φb p := hScalar 0
  have hS₂ : R₂ (R₂ φ₂) p₂ = (1-ε)*R (R φb) p := hScalar 1
  obtain ⟨g1,g2,b1,b2,_⟩ := RiiEps.first_strip_bondi_operator_identities hBg hClB hPosB hp hr
  obtain ⟨g1₂,g2₂,b1₂,b2₂,_⟩ :=
    RiiEps.first_strip_bondi_operator_identities hSol hCl₂ hPos₂ hp₂ (hRt.symm ▸ hr)
  change R G p = G p*rb p*(R φb p)^2 at g1
  change R (R G) p = G p*(rb p^2*(R φb p)^4 + (R φb p)^2 + 2*rb p*R φb p*R (R φb) p) at g2
  change R (bondiGammabar DB rb) p = -Λ*G p*rb p at b1
  change R (R (bondiGammabar DB rb)) p = -Λ*(G p + G p*rb p^2*(R φb p)^2) at b2
  change R₂ G₂ p₂ = G₂ p₂*r₂ p₂*(R₂ φ₂ p₂)^2 at g1₂
  change R₂ (R₂ G₂) p₂ =
    G₂ p₂*(r₂ p₂^2*(R₂ φ₂ p₂)^4 + (R₂ φ₂ p₂)^2 + 2*r₂ p₂*R₂ φ₂ p₂*R₂ (R₂ φ₂) p₂) at g2₂
  change R₂ (bondiGammabar D₂ r₂) p₂ = -Λ*G₂ p₂*r₂ p₂ at b1₂
  change R₂ (R₂ (bondiGammabar D₂ r₂)) p₂ =
    -Λ*(G₂ p₂ + G₂ p₂*r₂ p₂^2*(R₂ φ₂ p₂)^2) at b2₂
  refine ⟨hGTrace,?_⟩
  rw [g1,g2,b1,b2,g1₂,g2₂,b1₂,b2₂,hGTrace,hRt,hS₁,hS₂]
  dsimp only [σ]
  exact ⟨by ring,by ring,by ring,by ring⟩

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_terminalBondi
