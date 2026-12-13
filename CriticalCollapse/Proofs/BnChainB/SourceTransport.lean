module

public import CriticalCollapse.Proofs.BnChainB.AmbientClosure
public import CriticalCollapse.Proofs.BnChainB.ConeDataJets
public import CriticalCollapse.Proofs.BnChainB.FamilyFirstU

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Geom

/-- Graph node BNCD-TU, uniform separation of the second-strip edge
from the centre on a compact parameter set (BNCD-CLOSE §3.6).
Continuity and pointwise strict separation supply the common positive gap. -/
theorem bncdTU_strip_separation {E : Set ℝ} {l u : ℝ → ℝ}
    (hE : IsCompact E) (hl : ContinuousOn l E) (hu : ContinuousOn u E)
    (hgap : ∀ ε ∈ E, u ε < l ε) :
    ∃ δ > 0, ∀ ε ∈ E, δ ≤ l ε-u ε := by
  by_cases hne : E.Nonempty
  · obtain ⟨ε,hε,hmin⟩ := hE.exists_isMinOn hne (hl.sub hu)
    exact ⟨l ε-u ε,sub_pos.mpr (hgap ε hε),fun _ ht => hmin ht⟩
  · exact ⟨1,by norm_num,fun ε hε => (hne ⟨ε,hε⟩).elim⟩

/-- Graph nodes BNCD-TU/BNCD-ALG, compact source-family application
on the actual second-strip/exterior rectangle (BNCD-CLOSE §§3.6-3.7).
Full BN-05, R and Z conclusions are retained. U1 is instantiated
internally; the off-centre lower bound follows from the moving edge;
outgoing jet bounds follow from the prescribed data and compactness.
The explicit source-data jet continuity still requires its background/
chart instantiation, rather than an extra bound on the unknown solution. -/
theorem bncdTU_source_family
    {E : Set ℝ} {Λ uIn εstar κ₁ : ℝ} {X a₀ : ℝ → ℝ}
    {I J : ℝ → Set ℝ} {χ : ℝ → ℝ → ℝ}
    {Dmax cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    (hE : IsCompact E) (huIn : uIn ∈ Ioo (-1 : ℝ) 0)
    (hRange : E ⊆ Ioo (0 : ℝ) (min εstar (Elem.eps1 uIn)))
    (hXc : ContinuousOn X E) (hX : ∀ ε ∈ E, Elem.uEps ε < X ε)
    {l : ℝ → ℝ}
    (hlc : ContinuousOn l E)
    (hl : ∀ ε ∈ E, Elem.uEps ε < l ε ∧ l ε < X ε)
    (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εstar,
      kM uIn (Elem.uEps ε) (X ε) ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (kM uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ
        (paperChartDomain (I ε) (J ε) (χ ε) (kM uIn (Elem.uEps ε) (X ε)))
        (paperChartLapse (J ε) (χ ε) (Ω ε))
        (paperChartField (χ ε) (r ε)) (paperChartField (χ ε) (φ ε)) ∧
      (∀ p ∈ cone ε, Ω ε p = Ωd ε p ∧ r ε p = rd ε p ∧ φ ε p = φd ε p) ∧
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p = 0 ∧ Ω ε p = 1 ∧
        partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p = 1/2 ∧
        hawkingMass Λ (kM uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p = 0 ∧
        φ ε p = (1-ε)*a₀ p.1) ∧
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε),
        0 < partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV
        (paperChartDomain (I ε) (J ε) (χ ε) (kM uIn (Elem.uEps ε) (X ε)))
        (paperChartField (χ ε) (r ε)) p))
    (hBncdR : ∃ m > 0, ∀ ε ∈ E, ∀ p ∈ kM uIn (Elem.uEps ε) (X ε),
      m ≤ partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p ∧
      m*(p.2-p.1) ≤ r ε p ∧ ∀ δ > 0, δ ≤ p.2-p.1 → m*δ ≤ r ε p)
    (hBncdZ : ∃ M > 0, ∀ ε ∈ E, ∀ p ∈ kM uIn (Elem.uEps ε) (X ε),
      M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
      |partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p|+
      |partialV (kM uIn (Elem.uEps ε) (X ε)) (φ ε) p|+
      |partialV (kM uIn (Elem.uEps ε) (X ε)) (fun q => Real.log (Ω ε q)) p|+
      |φ ε p| ≤ M)
    (hCone : ∀ ε ∈ E, ∀ ξ ∈ Icc (l ε) (X ε), (Elem.uEps ε,ξ) ∈ cone ε)
    (hSourceJets : ∀ j : ℕ, j ≤ 3 →
      ContinuousOn (fun p : ℝ × ℝ =>
        |iteratedDerivWithin j (fun ξ => rd p.1 (Elem.uEps p.1,ξ))
          (Icc (l p.1) (X p.1)) ((1-p.2)*l p.1+p.2*X p.1)|+
        |iteratedDerivWithin j (fun ξ => φd p.1 (Elem.uEps p.1,ξ))
          (Icc (l p.1) (X p.1)) ((1-p.2)*l p.1+p.2*X p.1)|+
        |iteratedDerivWithin j (fun ξ => Real.log (Ωd p.1 (Elem.uEps p.1,ξ)))
          (Icc (l p.1) (X p.1)) ((1-p.2)*l p.1+p.2*X p.1)|)
        (E ×ˢ Icc (0 : ℝ) 1)) :
    ∃ K > 0, ∀ ε ∈ E, ∀ p ∈ Icc uIn (Elem.uEps ε) ×ˢ Icc (l ε) (X ε),
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        (|((partialV (kM uIn (Elem.uEps ε) (X ε)))^[j] (r ε)) p|+
          |((partialV (kM uIn (Elem.uEps ε) (X ε)))^[j] (φ ε)) p|+
          |((partialV (kM uIn (Elem.uEps ε) (X ε)))^[j]
            (fun q => Real.log (Ω ε q))) p| ≤ K) ∧
        |((partialV (kM uIn (Elem.uEps ε) (X ε)))^[j] (Ω ε)) p| ≤ K) ∧
      (∀ j : ℕ, j ≤ 2 →
        |partialU (kM uIn (Elem.uEps ε) (X ε))
          (((partialV (kM uIn (Elem.uEps ε) (X ε)))^[j]) (r ε)) p| ≤ K ∧
        |partialU (kM uIn (Elem.uEps ε) (X ε))
          (((partialV (kM uIn (Elem.uEps ε) (X ε)))^[j]) (φ ε)) p| ≤ K ∧
        |partialU (kM uIn (Elem.uEps ε) (X ε))
          (((partialV (kM uIn (Elem.uEps ε) (X ε)))^[j]) (fun q => Real.log (Ω ε q))) p| ≤ K ∧
        |partialU (kM uIn (Elem.uEps ε) (X ε))
          (((partialV (kM uIn (Elem.uEps ε) (X ε)))^[j]) (Ω ε)) p| ≤ K) := by
  have hu : ∀ ε ∈ E, uIn < Elem.uEps ε := by
    intro ε hε
    exact ((Elem.bn01_between_iff huIn.2 huIn.1 (hRange hε).1).mpr
      ((hRange hε).2.trans_le (min_le_right _ _))).1
  have hεstar : ∀ ε ∈ E, ε ∈ Ioo (0 : ℝ) εstar := fun ε hε =>
    ⟨(hRange hε).1,(hRange hε).2.trans_le (min_le_left _ _)⟩
  have hsub : ∀ ε ∈ E, Icc uIn (Elem.uEps ε) ×ˢ Icc (l ε) (X ε) ⊆
      kM uIn (Elem.uEps ε) (X ε) := by
    intro ε hε p hp
    exact ⟨hp.1.1,hp.1.2,hp.1.2.trans ((hl ε hε).1.le.trans hp.2.1),hp.2.2⟩
  have hconeD : ∀ ε ∈ E, ∀ ξ ∈ Icc (l ε) (X ε),
      (Elem.uEps ε,ξ) ∈ kM uIn (Elem.uEps ε) (X ε) :=
    fun ε hε ξ hξ => hsub ε hε ⟨⟨(hu ε hε).le,le_rfl⟩,hξ⟩
  obtain ⟨U,hU,hUbound⟩ := bncdU1_of_source_family hE huIn hRange hXc hX
    hBn05 hBncdR hBncdZ
  obtain ⟨m,hm,hR⟩ := hBncdR
  obtain ⟨M,hM,hZ⟩ := hBncdZ
  obtain ⟨c₀,hc₀,hB⟩ := hBn05
  have hsol : ∀ ε ∈ E,
      IsDoubleNullSolution 3 Λ (kM uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) :=
    fun ε hε => (hB ε (hεstar ε hε)).2.1
  obtain ⟨C,hC,hdata⟩ := bncdTU_compact_cone_data
    (E := E) (Λ := Λ) (u := Elem.uEps) (l := l) (X := X)
    (D := fun ε => kM uIn (Elem.uEps ε) (X ε)) (Ω := Ω) (r := r) (φ := φ)
    (rd := fun ε ξ => rd ε (Elem.uEps ε,ξ))
    (φd := fun ε ξ => φd ε (Elem.uEps ε,ξ))
    (ωd := fun ε ξ => Real.log (Ωd ε (Elem.uEps ε,ξ)))
    hE (fun ε hε => (hl ε hε).2)
    hsol hconeD (fun ε hε ξ hξ => by
      have hh := (hB ε (hεstar ε hε)).2.2.2.1 (Elem.uEps ε,ξ) (hCone ε hε ξ hξ)
      exact ⟨hh.2.1,hh.2.2,congrArg Real.log hh.1⟩) hSourceJets
  have huc : ContinuousOn Elem.uEps E := Elem.bn01_continuousOn.mono
    (fun ε hε => (hRange hε).1)
  obtain ⟨δ,hδ,hgap⟩ := bncdTU_strip_separation hE hlc huc (fun ε hε => (hl ε hε).1)
  let B := M+U+1
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  obtain ⟨K,hK,hbound⟩ := bncdALG_ambient_rectangle Λ (m*δ) B C (-uIn)
    (mul_pos hm hδ) hB1 hC.le
  refine ⟨K,hK,?_⟩
  intro ε hε
  apply hbound uIn (Elem.uEps ε) (l ε) (X ε)
    (kM uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε)
    (hu ε hε) (hl ε hε).2 (by linarith [Elem.uEps_neg (hRange hε).1])
    (hsol ε hε) (hsub ε hε)
  · intro p hp
    have hh := (hR ε hε p (hsub ε hε hp)).2.1
    have hd : δ ≤ p.2-p.1 := by linarith [hgap ε hε,hp.1.2,hp.2.1]
    exact (mul_le_mul_of_nonneg_left hd hm.le).trans hh
  · intro p hp
    have hz := hZ ε hε p (hsub ε hε hp)
    have hu := (hUbound ε hε).1 p (hsub ε hε hp)
    have ho := (hsol ε hε).2.2.2.2.2.1 p (hsub ε hε hp)
    rw [abs_of_nonneg hz.2.2.1,abs_of_pos ho]
    dsimp [B]
    refine ⟨by linarith [hz.2.2.2.1],by linarith [hz.2.1],?_,?_,?_,?_,?_⟩
    all_goals nlinarith [hz.2.2.2.2,
      abs_nonneg (partialU (kM uIn (Elem.uEps ε) (X ε)) (r ε) p),
      abs_nonneg (partialU (kM uIn (Elem.uEps ε) (X ε)) (φ ε) p),
      abs_nonneg (partialU (kM uIn (Elem.uEps ε) (X ε)) (fun q => Real.log (Ω ε q)) p),
      abs_nonneg (partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p),
      abs_nonneg (partialV (kM uIn (Elem.uEps ε) (X ε)) (φ ε) p),
      abs_nonneg (partialV (kM uIn (Elem.uEps ε) (X ε)) (fun q => Real.log (Ω ε q)) p),
      abs_nonneg (φ ε p)]
  · intro p hp
    have hh := (hUbound ε hε).1 p (hsub ε hε hp)
    dsimp [B]
    nlinarith [abs_nonneg (partialU (kM uIn (Elem.uEps ε) (X ε)) (r ε) p),
      abs_nonneg (partialU (kM uIn (Elem.uEps ε) (X ε)) (φ ε) p)]
  · intro ξ hξ k _ hk3
    exact hdata ε hε ξ hξ k hk3

/-- Graph nodes BNCD-TU/BNCD-ALG, compact source-family application
from a bound of the literal prescribed profiles (BNCD-CLOSE §§3.6-3.7).
Full BN-05/R/Z conclusions are retained; U1, separation, outgoing solution
jets, all transports and every ambient derivative transfer are derived.
The profile bound has an independent background/chart proof in
bncdTU_prescribed_background_data. -/
theorem bncdTU_source_family_of_prescribed_bound
    {E : Set ℝ} {Λ uIn εstar κ₁ : ℝ} {X a₀ : ℝ → ℝ}
    {I J : ℝ → Set ℝ} {χ : ℝ → ℝ → ℝ}
    {Dmax cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    (hE : IsCompact E) (huIn : uIn ∈ Ioo (-1 : ℝ) 0)
    (hRange : E ⊆ Ioo (0 : ℝ) (min εstar (Elem.eps1 uIn)))
    (hXc : ContinuousOn X E) (hX : ∀ ε ∈ E, Elem.uEps ε < X ε)
    {l : ℝ → ℝ}
    (hlc : ContinuousOn l E)
    (hl : ∀ ε ∈ E, Elem.uEps ε < l ε ∧ l ε < X ε)
    (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εstar,
      kM uIn (Elem.uEps ε) (X ε) ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (kM uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ
        (paperChartDomain (I ε) (J ε) (χ ε) (kM uIn (Elem.uEps ε) (X ε)))
        (paperChartLapse (J ε) (χ ε) (Ω ε))
        (paperChartField (χ ε) (r ε)) (paperChartField (χ ε) (φ ε)) ∧
      (∀ p ∈ cone ε, Ω ε p = Ωd ε p ∧ r ε p = rd ε p ∧ φ ε p = φd ε p) ∧
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p = 0 ∧ Ω ε p = 1 ∧
        partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p = 1/2 ∧
        hawkingMass Λ (kM uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p = 0 ∧
        φ ε p = (1-ε)*a₀ p.1) ∧
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε),
        0 < partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV
        (paperChartDomain (I ε) (J ε) (χ ε) (kM uIn (Elem.uEps ε) (X ε)))
        (paperChartField (χ ε) (r ε)) p))
    (hBncdR : ∃ m > 0, ∀ ε ∈ E, ∀ p ∈ kM uIn (Elem.uEps ε) (X ε),
      m ≤ partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p ∧
      m*(p.2-p.1) ≤ r ε p ∧ ∀ δ > 0, δ ≤ p.2-p.1 → m*δ ≤ r ε p)
    (hBncdZ : ∃ M > 0, ∀ ε ∈ E, ∀ p ∈ kM uIn (Elem.uEps ε) (X ε),
      M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
      |partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p|+
      |partialV (kM uIn (Elem.uEps ε) (X ε)) (φ ε) p|+
      |partialV (kM uIn (Elem.uEps ε) (X ε)) (fun q => Real.log (Ω ε q)) p|+
      |φ ε p| ≤ M)
    (hCone : ∀ ε ∈ E, ∀ ξ ∈ Icc (l ε) (X ε), (Elem.uEps ε,ξ) ∈ cone ε)
    (hPrescribed : ∃ C > 0, ∀ ε ∈ E, ∀ j : ℕ, j ≤ 3 → ∀ ξ ∈ Icc (l ε) (X ε),
      |iteratedDerivWithin j (fun y => rd ε (Elem.uEps ε,y)) (Icc (l ε) (X ε)) ξ|+
      |iteratedDerivWithin j (fun y => φd ε (Elem.uEps ε,y)) (Icc (l ε) (X ε)) ξ|+
      |iteratedDerivWithin j (fun y => Real.log (Ωd ε (Elem.uEps ε,y)))
        (Icc (l ε) (X ε)) ξ| ≤ C) :
    ∃ K > 0, ∀ ε ∈ E, ∀ p ∈ Icc uIn (Elem.uEps ε) ×ˢ Icc (l ε) (X ε),
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        (|((partialV (kM uIn (Elem.uEps ε) (X ε)))^[j] (r ε)) p|+
          |((partialV (kM uIn (Elem.uEps ε) (X ε)))^[j] (φ ε)) p|+
          |((partialV (kM uIn (Elem.uEps ε) (X ε)))^[j]
            (fun q => Real.log (Ω ε q))) p| ≤ K) ∧
        |((partialV (kM uIn (Elem.uEps ε) (X ε)))^[j] (Ω ε)) p| ≤ K) ∧
      (∀ j : ℕ, j ≤ 2 →
        |partialU (kM uIn (Elem.uEps ε) (X ε))
          (((partialV (kM uIn (Elem.uEps ε) (X ε)))^[j]) (r ε)) p| ≤ K ∧
        |partialU (kM uIn (Elem.uEps ε) (X ε))
          (((partialV (kM uIn (Elem.uEps ε) (X ε)))^[j]) (φ ε)) p| ≤ K ∧
        |partialU (kM uIn (Elem.uEps ε) (X ε))
          (((partialV (kM uIn (Elem.uEps ε) (X ε)))^[j]) (fun q => Real.log (Ω ε q))) p| ≤ K ∧
        |partialU (kM uIn (Elem.uEps ε) (X ε))
          (((partialV (kM uIn (Elem.uEps ε) (X ε)))^[j]) (Ω ε)) p| ≤ K) := by
  have hu : ∀ ε ∈ E, uIn < Elem.uEps ε := by
    intro ε hε
    exact ((Elem.bn01_between_iff huIn.2 huIn.1 (hRange hε).1).mpr
      ((hRange hε).2.trans_le (min_le_right _ _))).1
  have hεstar : ∀ ε ∈ E, ε ∈ Ioo (0 : ℝ) εstar := fun ε hε =>
    ⟨(hRange hε).1,(hRange hε).2.trans_le (min_le_left _ _)⟩
  have hsub : ∀ ε ∈ E, Icc uIn (Elem.uEps ε) ×ˢ Icc (l ε) (X ε) ⊆
      kM uIn (Elem.uEps ε) (X ε) := by
    intro ε hε p hp
    exact ⟨hp.1.1,hp.1.2,hp.1.2.trans ((hl ε hε).1.le.trans hp.2.1),hp.2.2⟩
  have hconeD : ∀ ε ∈ E, ∀ ξ ∈ Icc (l ε) (X ε),
      (Elem.uEps ε,ξ) ∈ kM uIn (Elem.uEps ε) (X ε) :=
    fun ε hε ξ hξ => hsub ε hε ⟨⟨(hu ε hε).le,le_rfl⟩,hξ⟩
  obtain ⟨U,hU,hUbound⟩ := bncdU1_of_source_family hE huIn hRange hXc hX
    hBn05 hBncdR hBncdZ
  obtain ⟨m,hm,hR⟩ := hBncdR
  obtain ⟨M,hM,hZ⟩ := hBncdZ
  obtain ⟨c₀,hc₀,hB⟩ := hBn05
  have hsol : ∀ ε ∈ E,
      IsDoubleNullSolution 3 Λ (kM uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) :=
    fun ε hε => (hB ε (hεstar ε hε)).2.1
  obtain ⟨C,hC,hdata⟩ := bncdTU_cone_jets_of_bound
    (E := E) (Λ := Λ) (u := Elem.uEps) (l := l) (X := X)
    (D := fun ε => kM uIn (Elem.uEps ε) (X ε)) (Ω := Ω) (r := r) (φ := φ)
    (rd := fun ε ξ => rd ε (Elem.uEps ε,ξ))
    (φd := fun ε ξ => φd ε (Elem.uEps ε,ξ))
    (ωd := fun ε ξ => Real.log (Ωd ε (Elem.uEps ε,ξ)))
    (fun ε hε => (hl ε hε).2)
    hsol hconeD (fun ε hε ξ hξ => by
      have hh := (hB ε (hεstar ε hε)).2.2.2.1 (Elem.uEps ε,ξ) (hCone ε hε ξ hξ)
      exact ⟨hh.2.1,hh.2.2,congrArg Real.log hh.1⟩) hPrescribed
  have huc : ContinuousOn Elem.uEps E := Elem.bn01_continuousOn.mono
    (fun ε hε => (hRange hε).1)
  obtain ⟨δ,hδ,hgap⟩ := bncdTU_strip_separation hE hlc huc (fun ε hε => (hl ε hε).1)
  let B := M+U+1
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  obtain ⟨K,hK,hbound⟩ := bncdALG_ambient_rectangle Λ (m*δ) B C (-uIn)
    (mul_pos hm hδ) hB1 hC.le
  refine ⟨K,hK,?_⟩
  intro ε hε
  apply hbound uIn (Elem.uEps ε) (l ε) (X ε)
    (kM uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε)
    (hu ε hε) (hl ε hε).2 (by linarith [Elem.uEps_neg (hRange hε).1])
    (hsol ε hε) (hsub ε hε)
  · intro p hp
    have hh := (hR ε hε p (hsub ε hε hp)).2.1
    have hd : δ ≤ p.2-p.1 := by linarith [hgap ε hε,hp.1.2,hp.2.1]
    exact (mul_le_mul_of_nonneg_left hd hm.le).trans hh
  · intro p hp
    have hz := hZ ε hε p (hsub ε hε hp)
    have hu := (hUbound ε hε).1 p (hsub ε hε hp)
    have ho := (hsol ε hε).2.2.2.2.2.1 p (hsub ε hε hp)
    rw [abs_of_nonneg hz.2.2.1,abs_of_pos ho]
    dsimp [B]
    refine ⟨by linarith [hz.2.2.2.1],by linarith [hz.2.1],?_,?_,?_,?_,?_⟩
    all_goals nlinarith [hz.2.2.2.2,
      abs_nonneg (partialU (kM uIn (Elem.uEps ε) (X ε)) (r ε) p),
      abs_nonneg (partialU (kM uIn (Elem.uEps ε) (X ε)) (φ ε) p),
      abs_nonneg (partialU (kM uIn (Elem.uEps ε) (X ε)) (fun q => Real.log (Ω ε q)) p),
      abs_nonneg (partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p),
      abs_nonneg (partialV (kM uIn (Elem.uEps ε) (X ε)) (φ ε) p),
      abs_nonneg (partialV (kM uIn (Elem.uEps ε) (X ε)) (fun q => Real.log (Ω ε q)) p),
      abs_nonneg (φ ε p)]
  · intro p hp
    have hh := (hUbound ε hε).1 p (hsub ε hε hp)
    dsimp [B]
    nlinarith [abs_nonneg (partialU (kM uIn (Elem.uEps ε) (X ε)) (r ε) p),
      abs_nonneg (partialU (kM uIn (Elem.uEps ε) (X ε)) (φ ε) p)]
  · intro ξ hξ k _ hk3
    exact hdata ε hε ξ hξ k hk3

end CriticalCollapse.BnChainB
