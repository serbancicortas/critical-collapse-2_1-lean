module

public import CriticalCollapse.Proofs.BnChainA.LandedBackgroundContinuity
public import CriticalCollapse.Proofs.BnChainA.CoordinateFamilyJets
public import CriticalCollapse.Proofs.BnChainA.UniformEpsilonCoordinate
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.CoordV

/-! The missing read-only interface support is replayed privately from the
same office snapshot as LandedBackgroundContinuity. Existing files are
unchanged. The actual background and all BNC-02 objects are constructed by
the new unconditional export on the same source fields. -/

@[expose] public section
namespace CriticalCollapse.BnChainA.SourceBncCharts
open Set

/-- Graph node BNC-02(v) (manuscript
L.2389–2391, L.2494, L.2634): both actual matching interfaces are
continuous on every admissible compact parameter interval. -/
private theorem bnc02_interfaces {c Λ a b : ℝ} (hc : c ≠ 0) (hΛ : Λ ≠ 0)
    (ha : 0 < a) (hb : b < 1) (n : ℕ) :
    ContinuousOn (fun ε => vCurve ((1-ε)*c) Λ (Elem.uEps ε)) (Icc a b) ∧
    ContinuousOn (fun ε => coordV n (vCurve ((1-ε)*c) Λ (Elem.uEps ε)))
      (Icc a b) := by
  have he : ∀ ε ∈ Icc a b, (1-ε)*c ≠ 0 := by
    intro ε hε
    exact mul_ne_zero (by linarith [hε.2]) hc
  have hu : ContinuousOn (fun ε => |Elem.uEps ε|) (Icc a b) :=
    (Elem.bn01_continuousOn.mono (fun ε hε => ha.trans_le hε.1)).abs
  have hpow : ContinuousOn (fun ε =>
      |Elem.uEps ε| ^ (1 + alphaC ((1-ε)*c) / ((1-ε)*c)^2)) (Icc a b) := by
    apply hu.rpow
    · unfold alphaC
      exact continuousOn_const.add
        ((by fun_prop : ContinuousOn (fun ε : ℝ =>
          (((1-ε)*c)^2)*((((1-ε)*c)^2)+1)) (Icc a b)).div
          (by fun_prop) (fun ε hε => pow_ne_zero 2 (he ε hε)))
    · intro ε hε
      exact Or.inl (abs_pos.mpr (Elem.uEps_neg (ha.trans_le hε.1)).ne).ne'
  have hz : ContinuousOn (fun ε => zC ((1-ε)*c)) (Icc a b) := by
    unfold zC
    exact continuousOn_const.sub (continuousOn_const.div (by fun_prop)
      (fun ε hε => mul_ne_zero (by norm_num) (pow_ne_zero 2 (he ε hε))))
  have hq : ContinuousOn (fun ε => 1 / ((1-ε)*c)^2) (Icc a b) :=
    continuousOn_const.div (by fun_prop) (fun ε hε => pow_ne_zero 2 (he ε hε))
  have hv : ContinuousOn (fun ε => vCurve ((1-ε)*c) Λ (Elem.uEps ε)) (Icc a b) := by
    unfold vCurve
    exact (((continuousOn_const.rpow hz (by intro ε hε; left; norm_num)).mul
      (continuousOn_const.rpow hq (fun ε hε => Or.inl (abs_ne_zero.mpr hΛ)))).mul hpow).neg
  refine ⟨hv, ?_⟩
  unfold coordV
  exact (hv.abs.rpow_const (fun ε hε => Or.inr (by positivity))).neg

end CriticalCollapse.BnChainA.SourceBncCharts


@[expose] public section
namespace CriticalCollapse.BnChainA.SourceBncCharts
open Set Filter Topology

/-- Graph node BNC-01, the actual moving first-strip interface lies
in one compact negative old-V interval on J (manuscript L.2389–2391,L.2634). The compact margins are
constructed from the actual interface, not assumed. -/
private theorem bnc01_source_first_range {n : ℕ} (hn : 4 ≤ n)
    {Λ a b uIn : ℝ} (hΛ : Λ < 0) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ A B : ℝ, A < B ∧ B < 0 ∧ A < B0.b0VGamma n uIn ∧
    ∀ ε ∈ Icc a b,
      coordV n (vCurve ((1-ε)*Elem.b0c n) Λ (Elem.uEps ε)) ∈ Icc A B := by
  let F := fun ε => coordV n (vCurve ((1-ε)*Elem.b0c n) Λ (Elem.uEps ε))
  have hc : ContinuousOn F (Icc a b) := (bnc02_interfaces
    (Elem.b0Par_c_pos n hn).ne' hΛ.ne ha hb n).2
  have hneg (ε : ℝ) (hε : ε ∈ Icc a b) : F ε < 0 := by
    have hu : 0 < |Elem.uEps ε| := abs_pos.mpr (Elem.uEps_neg (ha.trans_le hε.1)).ne
    have hl : 0 < |Λ| := abs_pos.mpr hΛ.ne
    have hv : vCurve ((1-ε)*Elem.b0c n) Λ (Elem.uEps ε) < 0 := by
      unfold vCurve
      exact neg_neg_of_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos hl _)) (Real.rpow_pos_of_pos hu _))
    exact B0.b0Vchart_neg hv
  have hne : (Icc a b).Nonempty := ⟨a,le_rfl,hab⟩
  obtain ⟨p,hp,hmin⟩ := isCompact_Icc.exists_isMinOn hne hc
  obtain ⟨q,hq,hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc
  have hq0 := hneg q hq
  let A := min (F p) (B0.b0VGamma n uIn)-1
  let B := F q/2
  have hAp : A < F p := by dsimp only [A]; linarith [min_le_left (F p) (B0.b0VGamma n uIn)]
  refine ⟨A,B,?_,by dsimp only [B]; linarith,?_,?_⟩
  · exact hAp.trans_le ((hmin hq).trans (by dsimp only [B]; linarith))
  · dsimp only [A]
    linarith [min_le_right (F p) (B0.b0VGamma n uIn)]
  · intro ε hε
    exact ⟨hAp.le.trans (hmin hε),(hmax hε).trans (by dsimp only [B]; linarith)⟩

end CriticalCollapse.BnChainA.SourceBncCharts



@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem YClass Gcc258
open scoped ContDiff

/-- Graph node BNC-01. The landed full
background and the complete BNC-02 construction yield the common source
coordinate, exact polygon image and all four C4 chart/inverse comparisons.
No named background or continuity hypothesis remains. All clauses of
B0-BG are retained on the SAME fields; constants precede the initial cone
and the compact epsilon family, including its moving interface envelope. -/
theorem bnc01_from_landed_background (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar κ C C_I : ℝ,
      0 < U ∧ 0 < Vstar ∧ 0 < κ ∧ 0 < C ∧ 0 < C_I ∧
      ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
      ∃ Ω2 r φ : ℝ × ℝ → ℝ,
    (    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) ∧
    (∀ p ∈ b0D uIn,
      partialV (b0D uIn) (fun q => r (toUV n q)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, paperLapse n Ω2 (u',p.2) * r (toUV n (u',p.2)) ∧
      1 / 2 ≤ partialV (b0D uIn) (fun q => r (toUV n q)) p ∧
      (p.2 - p.1) / 2 ≤ r (toUV n p)) ∧
    (∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)) ∧
    ((∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < r p) ∧
      ∀ p ∈ regionExt uIn V0,
        r (p.1,0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1,0) ∧ 0 < |p.1| / 2) ∧
    (∀ Vflat ∈ Ioc 0 V0,
      let rIn := gaugeF uIn r Vflat / 2
      let rBg := gaugeF uIn r V0 / 2
      (∀ ρ ∈ Icc 0 rIn, initialScalar n uIn V0 r φ ρ =
        φ (uIn,Function.invFunOn (gaugeF uIn r) (Icc (b0VGamma n uIn) V0) (2 * ρ))) ∧
      ContDiffOn ℝ 3 (initialScalar n uIn V0 r φ) (Icc 0 rIn) ∧
      ContDiffOn ℝ 3 (initialScalar n uIn V0 r φ) (Icc 0 rBg) ∧
      (Vflat < V0 → rIn < rBg) ∧
      derivWithin (initialScalar n uIn V0 r φ) (Icc 0 rIn) 0 = b0c n / |uIn|) ∧
    (0 < C_I ∧ 0 < C ∧ (let D := toUV n '' B0.regionII n Λ uIn
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ (2 : ℕ) - 1 / 2) *
          (|Λ| / (b0c n ^ (2 : ℕ) + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ (2 : ℕ)) *
            |p.1| ^ (b0c n ^ (2 : ℕ) + 2)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => Ω2 p / dV r p
      let logQ := fun p => Real.log (Ω2 p)
      (∀ p ∈ D,
        -- `C0 estimates II`
        C_I⁻¹ * |p.1| ≤ r p ∧ r p ≤ C_I * |p.1| ∧
        C_I⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ C_I * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ∧
        C_I⁻¹ * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV r p ∧
        dV r p ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        C_I⁻¹ * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ≤ Ω2 p ∧ Ω2 p ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        -- `du φ leading asymptotic`
        |dU φ p - (b0c n / |p.1|)| ≤ C_I * |p.1| ^ (1 - b0alpha n) ∧
        -- `bound for dV φ II`
        |dV φ p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        |dU (dV φ) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ))) ∧
        -- `bound for du Omega II`
        |dU logQ p| ≤ C_I * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV logQ p| + |dV logQ (uC p.2, p.2)| ≤
          C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 1) + |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV r) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        -- L.1732
        |dU (dU r) p| ≤ C_I * |p.1| ∧
        -- `bound for dV2 φ II`
        |Real.sqrt (r p) * dV (dV φ) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 5 / 2)) ∧
        |dU (dV (dV φ)) p| ≤
          C_I * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV logQ) p| ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ)) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV logQ) p| ≤
          C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV r)) p| ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        |dU (dV (dV r)) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) +
          |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV r)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 4) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 3)) ∧
        -- `bound for dV3 φ II`
        |Real.sqrt (r p) * dV (dV (dV φ)) p| ≤
          C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 7 / 2) + |p.2| ^ ((n : ℝ) - 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV logQ)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV r))) p| ≤ C_I * (|p.1| ^ (4 * (b0c n) ^ (2 : ℕ) + 5) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3))) ∧
      (∀ p ∈ D,
        |r p+p.1/2| ≤ C_I*|p.1|^((b0c n)^(2 : ℕ)+2) ∧
        |dU r p+1/2| ≤ C_I*|p.1|^(2 : ℕ) ∧
        |dV r p-dVa p| ≤ C_I*|dVa p| *|p.1|^(2-b0alpha n)) ∧
      (let RI := B0.regionI n Λ uIn
       let thetaC := fun v =>
         let p := (uCurve (b0c n) Λ v,v)
         Real.sqrt (r (toUV n p))*partialV RI (φ ∘ toUV n) p /
           partialV RI (r ∘ toUV n) p
       let phiC := fun u => φ (u,b0VC n Λ u)
       let approx := phiA (b0c n) Λ thetaC phiC
       let psi := fun p : ℝ × ℝ => φ p-approx (p.1,b0vOfV n p.2)
       (∀ p ∈ D,
         |approx (p.1,b0vOfV n p.2)+b0c n*Real.log (-p.1)-2*b0c n*Real.log 2| ≤
           C_I*|p.1|^(2-b0alpha n) ∧
         let E := regionIIRect n (b0c n) Λ uIn p.1 p.2
         (∫ W in b0VC n Λ p.1..p.2, (partialV E psi (p.1,W))^2)+
           (∫ u' in p.1..uC p.2, ∫ W in b0VC n Λ u'..p.2,
             |u'|⁻¹*(partialV E psi (u',W))^2) ≤
               |p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2))) ∧
       ∀ u ∈ Ico uIn 0, approx (u,Elem.b0vC n Λ u) = phiC u)) ∧
    (∀ p ∈ regionExt uIn V0,
        C⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C * |Real.log (-p.1)| ∧
        C⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φ p| ∧
        |partialU (regionExt uIn V0) φ p| ≤ C * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] φ) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φ))) p| ≤
              C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          C * |p.1| ^ (b0c n ^ (2 : ℕ) + 1) ∧
        |partialV (regionExt uIn V0) r p - κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          C * (|κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ C ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ω2 p ∧ Ω2 p ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        |partialU (regionExt uIn V0) Ω2 p| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Ω2 q))))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1))))) ∧
    ∃ εStar > 0,
    ∀ εFam ∈ Ioc 0 (min 1 (min εStar (eps1 uIn))),
    ∀ εa εb : ℝ, 0 < εa → εa ≤ εb → εb < εFam →
    ∀ vStar ∈ Ioo (uEps εa) 0,
    let h := bnc01Coordinate vStar (b0Vchart n)
    let H := bnc01CommonCoordinate n vStar
    let κh := bnc01Kappa n vStar
    ContDiffOn ℝ ∞ h (Iio 0) ∧ StrictMonoOn h (Iio 0) ∧
    (∀ v ≤ vStar, h v=v) ∧
    (∀ v ∈ Ico (vStar/2) 0, h v=b0Vchart n v+κh) ∧
    (∀ v < 0, H (b0Vchart n v)=h v) ∧
    (∀ V ≥ 0, H V=V+κh) ∧
    ∃ Cchart > 0, ∃ A B : ℝ,
    A < B ∧ B < 0 ∧ A < b0VGamma n uIn ∧
    (∀ ε ∈ Icc εa εb,
      coordV n (vCurve ((1-ε)*b0c n) Λ (uEps ε)) ∈ Icc A B) ∧
    (∀ ε ∈ Icc εa εb, ∀ u ≤ uEps ε, H (b0VGamma n u)=u) ∧
    (∀ ε ∈ Icc εa εb, ∀ W ∈ Icc 0 (bnTildeV n uIn V0 Ω2 r ε V0),
      let Vcut := Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) W
      let Xsharp := H Vcut
      ((fun p : ℝ × ℝ => (p.1,H p.2)) ''
        {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ε ∧
          b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ Vcut} =
          Bnc181.bnc04Domain uIn (uEps ε) Xsharp) ∧
      Convex ℝ (Bnc181.bnc04Domain uIn (uEps ε) Xsharp)) ∧
    IsIncrDiffeoOn 4 h (Function.invFunOn h (Icc uIn (vStar/2)))
        (Icc uIn (vStar/2)) (Icc (h uIn) (h (vStar/2))) ∧
    (∀ j : ℕ, j ≤ 4 →
      (∀ v ∈ Icc uIn (vStar/2),
        |iteratedDerivWithin j h (Icc uIn (vStar/2)) v| ≤ Cchart) ∧
      (∀ ξ ∈ Icc (h uIn) (h (vStar/2)),
        |iteratedDerivWithin j (Function.invFunOn h (Icc uIn (vStar/2)))
          (Icc (h uIn) (h (vStar/2))) ξ| ≤ Cchart)) ∧
    (IsIncrDiffeoOn 4 H (Function.invFunOn H (Icc (b0VGamma n uIn) V0))
        (Icc (b0VGamma n uIn) V0) (Icc uIn (H V0))) ∧
    (∀ j : ℕ, j ≤ 4 →
      (∀ V ∈ Icc (b0VGamma n uIn) V0,
        |iteratedDerivWithin j H (Icc (b0VGamma n uIn) V0) V| ≤ Cchart) ∧
      (∀ ξ ∈ Icc uIn (H V0),
        |iteratedDerivWithin j (Function.invFunOn H (Icc (b0VGamma n uIn) V0))
          (Icc uIn (H V0)) ξ| ≤ Cchart)) ∧
    (∀ ε ∈ Icc εa εb,
      let G := Function.invFunOn H (Icc A B)
      IsIncrDiffeoOn 4 (RiiEps.firstChartCoordinate n ε ∘ G)
        (H ∘ bnc01FirstInverse n ε) (Icc (H A) (H B))
          (Icc (RiiEps.firstChartCoordinate n ε A) (RiiEps.firstChartCoordinate n ε B)) ∧
      ∀ j : ℕ, j ≤ 4 →
        (∀ ξ ∈ Icc (H A) (H B),
          |iteratedDerivWithin j (RiiEps.firstChartCoordinate n ε ∘ G)
            (Icc (H A) (H B)) ξ| ≤ Cchart) ∧
        (∀ Z ∈ Icc (RiiEps.firstChartCoordinate n ε A) (RiiEps.firstChartCoordinate n ε B),
          |iteratedDerivWithin j (H ∘ bnc01FirstInverse n ε)
            (Icc (RiiEps.firstChartCoordinate n ε A) (RiiEps.firstChartCoordinate n ε B)) Z| ≤ Cchart)) ∧
    (∀ ε ∈ Icc εa εb,
      ContDiffOn ℝ 4 (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) ∧
      ContDiffOn ℝ 4 (Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0))
        (Icc 0 (bnTildeV n uIn V0 Ω2 r ε V0)) ∧
      ckNorm 4 V0 (bnTildeV n uIn V0 Ω2 r ε) +
        ckNorm 4 (bnTildeV n uIn V0 Ω2 r ε V0)
          (Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0)) ≤ Cchart) := by
  obtain ⟨UB,VB,κ,C,C_I,hUB,hVB,hκ,hC,hCI,provide⟩ :=
    bnc02_from_landed_background n hn Λ hΛ
  refine ⟨min UB (1/2),VB,κ,C,C_I,lt_min hUB (by norm_num),hVB,hκ,hC,hCI,?_⟩
  intro uIn V0 hu huIn hV0 hVstar
  obtain ⟨Ω2,r,φ,hBG,εStar,hStar,κ₁,hκ₁,κ₂,hκ₂,objects⟩ :=
    provide uIn V0 (hu.trans (min_le_left _ _)) huIn hV0 hVstar
  have huIn1 : -1 < uIn := by
    have hhalf : |uIn| ≤ (1/2:ℝ) := hu.trans (min_le_right _ _)
    linarith [neg_abs_le uIn]
  refine ⟨Ω2,r,φ,hBG,εStar,hStar,?_⟩
  intro εFam hFam εa εb ha hab hb vStar hStarV h H κh
  have hn1 : 1 ≤ n := by omega
  have hJ : Icc εa εb ⊆ Ioo (0:ℝ) 1 := by
    intro ε hε
    exact ⟨ha.trans_le hε.1,
      (hε.2.trans_lt hb).trans_le (hFam.2.trans (min_le_left _ _))⟩
  have hcut : εFam ≤ eps1 uIn :=
    hFam.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall (ε : ℝ) (hε : ε ∈ Icc εa εb) : uIn < uEps ε :=
    ((bn01_between_iff huIn huIn1 (hJ hε).1).mpr
      ((hε.2.trans_lt hb).trans_le hcut)).1
  have huStar : uIn < vStar := (hsmall εa ⟨le_rfl,hab⟩).trans hStarV.1
  have huHalf : uIn < vStar/2 := by linarith [hStarV.2]
  have hc := bnc01_coordinate_smooth hStarV.2 (bnc01_power_chart hn1).1
    (bnc01_power_chart hn1).2
  have htail := bnc01_coordinate_eq_exterior hStarV.2 (bnc01_power_chart hn1).1
    (bnc01_power_chart hn1).2
  have hv0 : ∀ v < 0, H (b0Vchart n v)=h v := by
    intro v hv
    change bnc01CommonCoordinate n vStar (b0Vchart n v)=h v
    rw [bnc01CommonCoordinate,ite_eq_left (b0Vchart_neg hv),bnc01_power_inverse hn1 hv]
  refine ⟨hc.1,hc.2.1,
    fun v hv => bnc01_coordinate_eq_identity hStarV.2 (bnc01_power_chart hn1).1
      (bnc01_power_chart hn1).2 hv,htail,hv0,
    fun V hV => by simp only [H,bnc01CommonCoordinate,ite_eq_right (not_lt.mpr hV),κh],?_⟩
  have oh := objects εFam hFam εa εb ha hab hb
  obtain ⟨M,hM,hMb⟩ := oh.2.2.2.1.2.2.1
  obtain ⟨A,B,hAB,hB,hA,hInterface⟩ := SourceBncCharts.bnc01_source_first_range (uIn := uIn) hn hΛ ha hab
    (hJ ⟨hab,le_rfl⟩).2
  obtain ⟨CS,hCS,hSb⟩ := bnc01_uniform_first_charts hn hStarV.2 ha hab
    (hJ ⟨hab,le_rfl⟩).2 hAB hB
  have hvh : ContDiffOn ℝ 4 h (Icc uIn (vStar/2)) :=
    (hc.1.of_le (by simp)).mono (fun v hv => hv.2.trans_lt (by linarith [hStarV.2]))
  have hpos : ∀ v ∈ Icc uIn (vStar/2), 0 < derivWithin h (Icc uIn (vStar/2)) v := by
    intro v hv
    have hv0 : v < 0 := hv.2.trans_lt (by linarith [hStarV.2])
    rw [(bnc01_coordinate_hasDerivAt hStarV.2 (bnc01_power_chart hn1).1
      (bnc01_power_chart hn1).2 hv0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc huHalf v hv)]
    exact (bnc01_slope_properties hStarV.2 (bnc01_power_chart hn1).1
      (bnc01_power_chart hn1).2).2.1 v hv0
  obtain ⟨hdh,Cv,hCv,hvb⟩ := bnc01_compact_diffeomorphism huHalf hvh hpos
  have hVrange : b0VGamma n uIn < V0 := (b0Vchart_neg huIn).trans hV0
  obtain ⟨hdH,CV,hCV,hVb⟩ := bnc01_common_compact_charts hn1 hStarV.2 hVrange
  have hH0 : H (b0VGamma n uIn)=uIn := bnc01_common_centre hn1 hStarV.2 huStar.le
  have hcH0 : bnc01CommonCoordinate n vStar (b0VGamma n uIn)=uIn := hH0
  rw [hcH0] at hdH hVb
  let Cchart := max (max Cv CV) (max CS M)
  have cV : Cv ≤ Cchart := (le_max_left _ _).trans (le_max_left _ _)
  have cOldV : CV ≤ Cchart := (le_max_right _ _).trans (le_max_left _ _)
  have cS : CS ≤ Cchart := (le_max_left _ _).trans (le_max_right _ _)
  have cM : M ≤ Cchart := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Cchart,hCv.trans_le cV,A,B,hAB,hB,hA,hInterface,?_,?_,hdh,?_,hdH,?_,?_,?_⟩
  · intro ε hε u hu
    exact (bnc01_family_polygon hn1 ha hStarV.1 hStarV.2 hV0.le ε hε (hsmall ε hε)).1 u hu
  · intro ε hε W hW Vcut Xsharp
    have hF := (hMb ε hε).2.1
    have hpF : ∀ V ∈ Icc 0 V0,
        0 < derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V :=
      fun V hV => hκ₁.trans_le (oh.2.2.2.1.2.1 ε hε V hV).2.1
    have hdF := (bnc01_compact_diffeomorphism hV0 hF hpF).1
    have hz : bnTildeV n uIn V0 Ω2 r ε 0=0 := by simp [bnTildeV]
    rw [hz] at hdF
    have hv := hdF.mapsTo_inv hW
    have hg := bnc01_family_polygon hn1 ha hStarV.1 hStarV.2 hv.1 ε hε (hsmall ε hε)
    exact ⟨hg.2.1,hg.2.2.1⟩
  · intro j hj
    exact ⟨fun v hv => ((hvb j hj).1 v hv).trans cV,
      fun ξ hξ => ((hvb j hj).2 ξ hξ).trans cV⟩
  · intro j hj
    exact ⟨fun V hV => ((hVb j hj).1 V hV).trans cOldV,
      fun ξ hξ => ((hVb j hj).2 ξ hξ).trans cOldV⟩
  · intro ε hε G
    refine ⟨(hSb ε hε).1,?_⟩
    intro j hj
    exact ⟨fun ξ hξ => (((hSb ε hε).2 j hj).1 ξ hξ).trans cS,
      fun Z hZ => (((hSb ε hε).2 j hj).2 Z hZ).trans cS⟩
  · intro ε hε
    exact ⟨(hMb ε hε).2.1,(hMb ε hε).2.2.1,(hMb ε hε).2.2.2.trans cM⟩


end CriticalCollapse.BnChainA
