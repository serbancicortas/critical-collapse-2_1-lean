module

public import CriticalCollapse.Proofs.RiiEps.RadialRestrictions
public import CriticalCollapse.Section4.UCurve
public import CriticalCollapse.Section4.PhiA
public import CriticalCollapse.Section4.RegionIIRect
public import CriticalCollapse.Proofs.Elem.B0Par

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set B0 Elem

/-- Graph node RIIE1-BGREG (review C-BG), physical interval helper:
the original negative half-cone lies above radius |u_in|/4 and below the
actual V=0 radius. These facts follow from B0-MONO and continuity of the
fixed joined solution, including the seam. -/
theorem background_physical_radius_range_of_smooth
    {n : ℕ} (hn : 1 ≤ n) {L uIn V0 : ℝ} (huIn : uIn < 0) (hV0 : 0 ≤ V0)
    {Omega2 r phi : ℝ × ℝ → ℝ}
    (sol : IsDoubleNullSolution 3 L (B0.b0P n uIn V0) Omega2 r phi)
    (original : ContDiffOn ℝ 3 (r ∘ B0.toUV n) (B0.b0D uIn))
    (mono : ∀ p ∈ B0.b0D uIn,
      1/2 ≤ partialV (B0.b0D uIn) (r ∘ B0.toUV n) p ∧
      (p.2-p.1)/2 ≤ r (B0.toUV n p)) :
    ∀ v ∈ Icc (uIn/2) 0,
      |uIn|/4 ≤ r (uIn,B0.b0Vchart n v) ∧
      r (uIn,B0.b0Vchart n v) ≤ r (uIn,0) := by
  have hq : 0 < 1/(2*(n : ℝ)) := B0.chartExp_pos hn
  have hz : B0.b0Vchart n 0 = 0 := by
    unfold B0.b0Vchart
    rw [abs_zero,Real.zero_rpow hq.ne',neg_zero]
  have hGamma : B0.b0VGamma n uIn < 0 := B0.b0Vchart_neg huIn
  have hmap : MapsTo (fun v => (uIn,B0.b0Vchart n v)) (Icc (uIn/2) 0)
      (B0.b0P n uIn V0) := by
    intro v hv
    have hvlo : uIn ≤ v := by linarith [hv.1]
    by_cases hv0 : v < 0
    · exact ⟨le_rfl,huIn,(B0.b0Vchart_le_iff hn huIn hv0).2 hvlo,
        (B0.b0Vchart_neg hv0).le.trans hV0⟩
    · have heq : v = 0 := by linarith [hv.2]
      subst v
      exact ⟨le_rfl,huIn,by simpa only [hz] using hGamma.le,by simpa only [hz] using hV0⟩
  have hchart : Continuous (B0.b0Vchart n) :=
    (continuous_abs.rpow_const (fun _ => Or.inr hq.le)).neg
  have hc : ContinuousOn (fun v => r (uIn,B0.b0Vchart n v)) (Icc (uIn/2) 0) :=
    sol.2.2.2.1.continuousOn.comp
      (continuous_const.prodMk hchart).continuousOn hmap
  have hder : ∀ v ∈ Ioo (uIn/2) 0,
      HasDerivWithinAt (fun v => r (uIn,B0.b0Vchart n v))
        (partialV (B0.b0D uIn) (r ∘ B0.toUV n) (uIn,v)) (Ioo (uIn/2) 0) v := by
    intro v hv
    have hmapD : MapsTo (fun v : ℝ => (uIn,v)) (Ioo (uIn/2) 0) (B0.b0D uIn) := by
      intro t ht
      exact ⟨le_rfl,by linarith [ht.1],ht.2⟩
    have hd := ((original (uIn,v) (hmapD hv)).differentiableWithinAt
      (by norm_num : (3 : WithTop ℕ∞) ≠ 0)).hasFDerivWithinAt
    have hl : HasDerivWithinAt (fun v : ℝ => (uIn,v)) ((0 : ℝ),1) (Ioo (uIn/2) 0) v :=
      (hasDerivWithinAt_const v (Ioo (uIn/2) 0) uIn).prodMk
        (hasDerivWithinAt_id v (Ioo (uIn/2) 0))
    exact hd.comp_hasDerivWithinAt v hl hmapD
  have hinc : StrictMonoOn (fun v => r (uIn,B0.b0Vchart n v)) (Icc (uIn/2) 0) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hc
      (f' := fun v => partialV (B0.b0D uIn) (r ∘ B0.toUV n) (uIn,v))
    · simpa only [interior_Icc] using hder
    · intro v hv
      rw [interior_Icc] at hv
      have hp : (uIn,v) ∈ B0.b0D uIn := ⟨le_rfl,by linarith [hv.1],hv.2⟩
      linarith [(mono (uIn,v) hp).1]
  have hbase : |uIn|/4 ≤ r (uIn,B0.b0Vchart n (uIn/2)) := by
    have hb := (mono (uIn,uIn/2) ⟨le_rfl,by linarith,by linarith⟩).2
    rw [abs_of_neg huIn]
    dsimp only [B0.toUV] at hb
    linarith
  intro v hv
  have hlo := hinc.monotoneOn ⟨le_rfl,by linarith⟩ hv hv.1
  have hhi := hinc.monotoneOn hv ⟨by linarith,le_rfl⟩ hv.2
  exact ⟨hbase.trans hlo,by simpa only [hz] using hhi⟩

/-- Graph node RIIE1-BGREG (RIIE1-CLOSE §7, review C-BG).
The complete B0-BG conclusion (BRANCH-ZERO L188-195) is retained in one
named predecessor, with both quantitative coefficients fixed before the cone:
SOL, MONO, EXTPOS, both RPOS clauses, DATA, and the
quantitative IN41-c / IN51(b) tables (L124-140, L151-156). The constants in
those tables are not used to replace the selected background by another
exterior. The actual inverse radial datum on the fixed whole cone is C3;
its bounded jets match at the physical V=0 radius. The single fixed interval
contains all comparison radii after an explicit per-cone epsilon cutoff. -/
theorem riiE1BGREG_of_B0BG
    (n : ℕ) (hn : 4 ≤ n) (L : ℝ) (hL : L < 0) (C_I C_E : ℝ) :
    ∃ U0 > 0, U0 ≤ 1 ∧
      ∀ (uIn V0 : ℝ), -U0 ≤ uIn → uIn < 0 → 0 < V0 →
      ∀ (Omega2 r phi : ℝ × ℝ → ℝ),
      ∀ (hB0BG :
      (
      IsDoubleNullSolution 3 L (B0.b0P n uIn V0) Omega2 r phi ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (backgroundOriginalLapse n Omega2) (B0.b0D uIn) ∧
        ContDiffOn ℝ k (r ∘ B0.toUV n) (B0.b0D uIn) ∧
        ContDiffOn ℝ k (phi ∘ B0.toUV n) (B0.b0D uIn)) ∧
      (∀ u ∈ Ico uIn 0,
        r (u,B0.b0VGamma n u) = 0 ∧
        hawkingMass L (B0.b0P n uIn V0) Omega2 r (u,B0.b0VGamma n u) = 0 ∧
        phi (u,B0.b0VGamma n u) = -(Elem.b0c n)*Real.log (-u) ∧
        partialV (B0.b0D uIn) (r ∘ B0.toUV n) (u,u) = 1/2))
    ∧ ( ∀ p ∈ B0.b0D uIn,
      partialV (B0.b0D uIn) (r ∘ B0.toUV n) p = 1/2+(|L|/2)*
        (∫ s in p.1..p.2, backgroundOriginalLapse n Omega2 (s,p.2)*
          r (B0.toUV n (s,p.2))) ∧
      1/2 ≤ partialV (B0.b0D uIn) (r ∘ B0.toUV n) p ∧
      (p.2-p.1)/2 ≤ r (B0.toUV n p))
    ∧ ( ∀ p ∈ B0.regionExt uIn V0,
      ((n : ℝ)*4^(-2*(Elem.b0c n)^2)*|L|/((Elem.b0c n)^2+2)/4)*
        |p.1|^((Elem.b0c n)^2+2) ≤ partialV (B0.b0P n uIn V0) r p ∧
      0 < partialV (B0.b0P n uIn V0) r p)
    ∧ ((∀ p ∈ B0.b0P n uIn V0,
      p.2 ≠ B0.b0VGamma n p.1 → 0 < r p) ∧
      ∀ p ∈ B0.regionExt uIn V0,
        r (p.1,0) ≤ r p ∧ |p.1|/2 ≤ r (p.1,0) ∧ 0 < |p.1|/2)
    ∧ ( ∀ Vflat ∈ Ioc 0 V0,
      ContDiffOn ℝ 3 (backgroundConeData n uIn V0 r phi) (Icc 0 (r (uIn,Vflat))) ∧
      derivWithin (backgroundConeData n uIn V0 r phi) (Icc 0 (r (uIn,Vflat))) 0 =
        Elem.b0c n/|uIn| ∧
      (Vflat < V0 → r (uIn,Vflat) ∈ Ioo 0 (r (uIn,V0))))
    ∧ (0 < C_I ∧ 0 < C_E ∧
      let D := toUV n '' regionII n L uIn
      let uC := fun V => uCurve (b0c n) L (b0vOfV n V)
      let dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ 2 - 1 / 2) *
          (|L| / (b0c n ^ 2 + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ 2) *
            |p.1| ^ (b0c n ^ 2 + 2)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => Omega2 p / dV r p
      let logQ := fun p => Real.log (Omega2 p)
      (∀ p ∈ D,
        -- `C0 estimates II`
        C_I⁻¹ * |p.1| ≤ r p ∧ r p ≤ C_I * |p.1| ∧
        C_I⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ 2))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ C_I * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ 2))⁻¹ ∧
        C_I⁻¹ * (|p.1| ^ ((b0c n) ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV r p ∧
        dV r p ≤ C_I * (|p.1| ^ ((b0c n) ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        C_I⁻¹ * |p.1| ^ ((b0c n) ^ 2) ≤ Omega2 p ∧ Omega2 p ≤ C_I * |p.1| ^ ((b0c n) ^ 2) ∧
        -- `du phi leading asymptotic`
        |dU phi p - (b0c n / |p.1|)| ≤ C_I * |p.1| ^ (1 - b0alpha n) ∧
        -- `bound for dV phi II`
        |dV phi p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ 2 + 1)) ∧
        |dU (dV phi) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ 2)) ∧
        -- `bound for du Omega II`
        |dU logQ p| ≤ C_I * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV logQ p| + |dV logQ (uC p.2, p.2)| ≤
          C_I * (|p.1| ^ ((b0c n) ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV r) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ 2 + 3) +
          |p.1| ^ ((b0c n) ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        -- L.1732
        |dU (dU r) p| ≤ C_I * |p.1| ∧
        -- `bound for dV2 phi II`
        |Real.sqrt (r p) * dV (dV phi) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ 2 + 5 / 2)) ∧
        |dU (dV (dV phi)) p| ≤
          C_I * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ 2 + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV logQ) p| ≤ C_I * (|p.1| ^ ((b0c n) ^ 2) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV logQ) p| ≤
          C_I * (|p.1| ^ (2 * (b0c n) ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV r)) p| ≤ C_I * |p.1| ^ ((b0c n) ^ 2) ∧
        |dU (dV (dV r)) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ 2 + 2) +
          |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ 2 + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV r)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ 2 + 4) +
          |p.1| ^ ((b0c n) ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 3)) ∧
        -- `bound for dV3 phi II`
        |Real.sqrt (r p) * dV (dV (dV phi)) p| ≤
          C_I * (|p.1| ^ (3 * (b0c n) ^ 2 + 7 / 2) + |p.2| ^ ((n : ℝ) - 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ 2 + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV logQ)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ 2 + 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV r))) p| ≤ C_I * (|p.1| ^ (4 * (b0c n) ^ 2 + 5) +
          |p.1| ^ ((b0c n) ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3))) ∧
      (∀ p ∈ D,
        |r p+p.1/2| ≤ C_I*|p.1|^((b0c n)^2+2) ∧
        |dU r p+1/2| ≤ C_I*|p.1|^(2 : ℕ) ∧
        |dV r p-dVa p| ≤ C_I*|dVa p| *|p.1|^(2-b0alpha n)) ∧
      (let RI := B0.regionI n L uIn
       let thetaC := fun v =>
         let p := (uCurve (b0c n) L v,v)
         Real.sqrt (r (toUV n p))*partialV RI (phi ∘ toUV n) p /
           partialV RI (r ∘ toUV n) p
       let phiC := fun u => phi (u,b0VC n L u)
       let approx := phiA (b0c n) L thetaC phiC
       let psi := fun p : ℝ × ℝ => phi p-approx (p.1,b0vOfV n p.2)
       (∀ p ∈ D,
         |approx (p.1,b0vOfV n p.2)+b0c n*Real.log (-p.1)-2*b0c n*Real.log 2| ≤
           C_I*|p.1|^(2-b0alpha n) ∧
         let E := regionIIRect n (b0c n) L uIn p.1 p.2
         (∫ W in b0VC n L p.1..p.2, (partialV E psi (p.1,W))^2)+
           (∫ u' in p.1..uC p.2, ∫ W in b0VC n L u'..p.2,
             |u'|⁻¹*(partialV E psi (u',W))^2) ≤
               |p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2))) ∧
       ∀ u ∈ Ico uIn 0, approx (u,Elem.b0vC n L u) = phiC u) ∧
      ∀ p ∈ regionExt uIn V0,
        C_E⁻¹ * |Real.log (-p.1)| ≤ |phi p| ∧ |phi p| ≤ C_E * |Real.log (-p.1)| ∧
        C_E⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) phi p| ∧
        |partialU (regionExt uIn V0) phi p| ≤ C_E * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] phi) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) phi))) p| ≤
              C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ C_E * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          C_E * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) r p - ((n : ℝ)*4^(-2*(b0c n)^2)*|L|/((b0c n)^2+2)) / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          C_E * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          C_E * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ C_E ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              C_E * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        C_E⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ Omega2 p ∧ Omega2 p ≤ C_E * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V0) Omega2 p| ≤ C_E * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Omega2 q))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Omega2 q))))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)))),
    let J := Icc 0 (r (uIn,V0))
    let f := backgroundConeData n uIn V0 r phi
    ContDiffOn ℝ 3 f J ∧
    (∃ B > 0, ∀ i : ℕ, i ≤ 3 → ∀ rho ∈ J,
      |iteratedDerivWithin i f J rho| ≤ B) ∧
    (∀ i : ℕ, i ≤ 3 →
      Filter.Tendsto (iteratedDerivWithin i f J)
        (nhdsWithin (r (uIn,0)) (Icc 0 (r (uIn,0))))
        (nhds (iteratedDerivWithin i f J (r (uIn,0)))) ∧
      Filter.Tendsto (iteratedDerivWithin i f J)
        (nhdsWithin (r (uIn,0)) (Icc (r (uIn,0)) (r (uIn,V0))))
        (nhds (iteratedDerivWithin i f J (r (uIn,0))))) ∧
    0 < r (uIn,0) ∧ r (uIn,0) < r (uIn,V0) ∧
    (∀ v ∈ Icc (uIn/2) 0,
      |uIn|/4 ≤ r (uIn,B0.b0Vchart n v) ∧
      r (uIn,B0.b0Vchart n v) ≤ r (uIn,0)) ∧
    (∀ eps : ℝ, 0 < eps → eps ≤ 1/16 →
      Icc (vCurve ((1-eps)*Elem.b0c n) L uIn)
        (vCurve ((1-eps)*Elem.b0c n) L (sourceConeCutoff eps)) ⊆ Icc (uIn/2) 0) ∧
    (∃ d > 0, ∀ v ∈ Icc (uIn/2) 0,
      d ≤ r (uIn,B0.b0Vchart n v) ∧
      r (uIn,B0.b0Vchart n v) ≤ r (uIn,V0)-d) ∧
    (∀ R W epsIn : ℝ, 0 ≤ R → 0 ≤ W → 0 < epsIn →
      ∃ epsStar > 0, epsStar ≤ epsIn ∧
        ∀ eps v rhoE : ℝ, 0 ≤ eps → eps ≤ epsStar → v ∈ Icc (uIn/2) 0 →
          |rhoE-r (uIn,B0.b0Vchart n v)| ≤ R*eps+W*eps^2 →
          rhoE ∈ J ∧ uIcc rhoE (r (uIn,B0.b0Vchart n v)) ⊆ J) ∧
    StrictMonoOn (fun V => r (uIn,V)) (Icc (B0.b0VGamma n uIn) V0) ∧
    (∀ V ∈ Icc (B0.b0VGamma n uIn) V0,
      f (r (uIn,V)) = phi (uIn,V)) ∧
    (∀ i : ℕ, i ≤ 3 →
      iteratedDerivWithin i f (Icc 0 (r (uIn,0))) (r (uIn,0)) =
        iteratedDerivWithin i f J (r (uIn,0)) ∧
      iteratedDerivWithin i f (Icc (r (uIn,0)) (r (uIn,V0))) (r (uIn,0)) =
        iteratedDerivWithin i f J (r (uIn,0))) ∧
    (∀ a b : ℝ, a < b → B0.b0VGamma n uIn ≤ a → b ≤ V0 →
      ∀ i : ℕ, i ≤ 3 → ∀ rho ∈ (fun V => r (uIn,V)) '' Icc a b,
        iteratedDerivWithin i (radialSliceData r phi uIn a b)
          ((fun V => r (uIn,V)) '' Icc a b) rho = iteratedDerivWithin i f J rho) := by
  obtain ⟨U0,hU0,hU01,hinterval⟩ := source_matching_interval_subset n hn L hL
  refine ⟨U0,hU0,hU01,?_⟩
  intro uIn V0 huLower huIn hV0 Omega2 r phi hB0BG
  obtain ⟨hB0SOL,hB0MONO,hB0EXTPOS,hB0RPOSfull,hB0DATA,_hQuantitative⟩ := hB0BG
  have hB0RPOS := hB0RPOSfull.1
  rcases hB0SOL with ⟨hsol,hsmooth,hcenter⟩
  have hdata := (hB0DATA V0 ⟨hV0,le_rfl⟩).1
  have hGamma : B0.b0VGamma n uIn < 0 := B0.b0Vchart_neg huIn
  have hzeroP : (uIn,(0 : ℝ)) ∈ B0.b0P n uIn V0 :=
    ⟨le_rfl,huIn,hGamma.le,hV0.le⟩
  have hrzero : 0 < r (uIn,0) := hB0RPOS (uIn,0) hzeroP (ne_of_gt hGamma)
  have hmap : MapsTo (fun V : ℝ => (uIn,V)) (Icc 0 V0) (B0.b0P n uIn V0) := by
    intro V hV
    exact ⟨le_rfl,huIn,hGamma.le.trans hV.1,hV.2⟩
  have hR := hsol.2.2.2.1
  have hslice : ContDiffOn ℝ 4 (fun V => r (uIn,V)) (Icc 0 V0) :=
    hR.comp (by fun_prop) hmap
  have hder : ∀ V ∈ Icc 0 V0,
      HasDerivWithinAt (fun V => r (uIn,V))
        (partialV (B0.b0P n uIn V0) r (uIn,V)) (Icc 0 V0) V := by
    intro V hV
    have hline : HasDerivWithinAt (fun V : ℝ => (uIn,V)) ((0 : ℝ),1) (Icc 0 V0) V :=
      (hasDerivWithinAt_const V (Icc 0 V0) uIn).prodMk (hasDerivWithinAt_id V (Icc 0 V0))
    exact ((hR (uIn,V) (hmap hV)).differentiableWithinAt (by norm_num)).hasFDerivWithinAt.comp_hasDerivWithinAt V hline hmap
  have hinc : StrictMonoOn (fun V => r (uIn,V)) (Icc 0 V0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 V0) hslice.continuousOn
      (fun V hV => (hder V (interior_subset hV)).mono interior_subset)
      (fun V hV => (hB0EXTPOS (uIn,V) ⟨le_rfl,huIn,(interior_subset hV).1,(interior_subset hV).2⟩).2)
  have hrlt := hinc ⟨le_rfl,hV0.le⟩ ⟨hV0.le,le_rfl⟩ hV0
  have hrend : 0 < r (uIn,V0) := hrzero.trans hrlt
  have hrange := background_physical_radius_range_of_smooth (by omega : 1 ≤ n) huIn hV0.le
    hsol (hsmooth 3).2.1 (fun p hp => (hB0MONO p hp).2)
  have hmargin : ∃ d > 0, ∀ v ∈ Icc (uIn/2) 0,
      d ≤ r (uIn,B0.b0Vchart n v) ∧
      r (uIn,B0.b0Vchart n v) ≤ r (uIn,V0)-d := by
    have hU : 0 < |uIn| := abs_pos.mpr huIn.ne
    refine ⟨min (|uIn|/4) (r (uIn,V0)-r (uIn,0)),
      lt_min (by positivity) (sub_pos.mpr hrlt),?_⟩
    intro v hv
    exact ⟨(min_le_left _ _).trans (hrange v hv).1,
      by linarith [(hrange v hv).2,min_le_right (|uIn|/4) (r (uIn,V0)-r (uIn,0))]⟩
  have hincFull := background_radius_strictMono (by omega : 1 ≤ n) huIn hV0
    hsol (hsmooth 3).2.1 (fun p hp => (hB0MONO p hp).2.1)
    (fun p hp => (hB0EXTPOS p hp).2)
  have hrangeFull : (fun V => r (uIn,V)) '' Icc (B0.b0VGamma n uIn) V0 ⊆
      Icc 0 (r (uIn,V0)) := by
    rintro rho ⟨V,hV,rfl⟩
    have hz := (hcenter uIn ⟨le_rfl,huIn⟩).1
    exact ⟨by simpa only [hz] using
      hincFull.monotoneOn ⟨le_rfl,hGamma.le.trans hV0.le⟩ hV hV.1,
      hincFull.monotoneOn hV ⟨hGamma.le.trans hV0.le,le_rfl⟩ hV.2⟩
  have hsliceFull : ContDiffOn ℝ 4 (fun V => r (uIn,V))
      (Icc (B0.b0VGamma n uIn) V0) := hR.comp (by fun_prop)
        (fun V hV => ⟨le_rfl,huIn,hV⟩)
  have hrestrict : ∀ a b : ℝ, a < b → B0.b0VGamma n uIn ≤ a → b ≤ V0 →
      ∀ i : ℕ, i ≤ 3 → ∀ rho ∈ (fun V => r (uIn,V)) '' Icc a b,
        iteratedDerivWithin i (radialSliceData r phi uIn a b)
          ((fun V => r (uIn,V)) '' Icc a b) rho =
        iteratedDerivWithin i (backgroundConeData n uIn V0 r phi) (Icc 0 (r (uIn,V0))) rho := by
    intro a b hab ha hb
    have hsub : Icc a b ⊆ Icc (B0.b0VGamma n uIn) V0 :=
      fun V hV => ⟨ha.trans hV.1,hV.2.trans hb⟩
    exact background_restricted_slice_jets hab hincFull hsub
      (hsliceFull.continuousOn.mono hsub)
      ((image_mono hsub).trans hrangeFull) hrend hdata
  refine ⟨hdata,background_jet_bound hrend hdata,
    background_matching_jets hrend ⟨hrzero.le,hrlt.le⟩ hdata,
    hrzero,hrlt,hrange,hinterval uIn huLower huIn,hmargin,?_,hincFull,
    (fun V hV => backgroundConeData_at_radius hincFull hV),
    adjacent_radial_jets hrzero hrlt hdata,hrestrict⟩
  intro R W epsIn hR hW hepsIn
  obtain ⟨d,hd,hmargin⟩ := hmargin
  refine ⟨min epsIn (min 1 (d/(2*(R+W+1)))),by positivity,min_le_left _ _,?_⟩
  intro eps v rhoE heps hepsStar hv herror
  obtain ⟨_,_,hEin,_,hsegment⟩ := radius_margin (a := 0) (b := r (uIn,V0)) hd hR hW heps hepsStar
    (by simpa only [zero_add] using hmargin v hv) herror
  exact ⟨hEin,hsegment⟩

end CriticalCollapse.RiiEps
