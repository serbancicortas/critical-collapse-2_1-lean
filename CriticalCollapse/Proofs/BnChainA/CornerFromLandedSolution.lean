module

public import CriticalCollapse.Proofs.Prio9.LocalCompatibility
public import CriticalCollapse.Proofs.Prio9.BackgroundChart
public import CriticalCollapse.Proofs.Prio9.BackgroundCentre
public import CriticalCollapse.Proofs.LocRi191.RegionPast
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.B0ChainA.Ninth.Complete

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem CentreExt Prio9
open scoped ContDiff

/-- Graph node BN-06: all four corner
jet clauses for one given global source solution. Monotonicity and the
normalised smooth centre germ follow internally from its full SOL clauses;
no exterior estimate or identification of separately chosen fields is used.
This analytic application is instantiated by the landed producer below. -/
theorem bn06_on_solution {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 ε : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) (huIn1 : -1 < uIn) (hV0 : 0 < V0)
    (hε : ε ∈ Ioo 0 (min (eps1 uIn) 1))
    (hsolution : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u)=0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u)=0 ∧
        φ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u)/
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2) :
    let c := uEps ε
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧ c+H < 0 ∧
    ∀ ωC : ℝ → ℝ,
    ContDiffOn ℝ 3 ωC (Icc c (c+H)) → ωC c = 0 →
    (∀ v ∈ Icc c (c+H),
      derivWithin ωC (Icc c (c+H)) v *
        derivWithin (fun z => r (toUV n (c,z))) (Icc c (c+H)) v =
      iteratedDerivWithin 2 (fun z => r (toUV n (c,z))) (Icc c (c+H)) v +
        r (toUV n (c,v)) *
          (derivWithin (fun z => (1-ε)*φ (toUV n (c,z))) (Icc c (c+H)) v *
           derivWithin (fun z => (1-ε)*φ (toUV n (c,z))) (Icc c (c+H)) v)) →
    ∃ W₁ r₁ φ₁ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (centreTriangle c (c+H)) W₁ r₁ φ₁ ∧
      HasCenterData (centreTriangle c (c+H))
        (fun t => (1-ε)*(-b0c n*Real.log (-t))) W₁ r₁ φ₁ ∧
      ContDiffOn ℝ ∞ r₁ (centreTriangle c (c+H)) ∧
      ContDiffOn ℝ ∞ W₁ (centreTriangle c (c+H)) ∧
      ContDiffOn ℝ ∞ φ₁ (centreTriangle c (c+H)) ∧
    (∀ j ≤ 5, iteratedDerivWithin j (fun v => (1-ε)*φ (toUV n (c,v))) (Icc c (c+H)) c =
      iteratedDerivWithin j (fun v => φ₁ (c,v)) (Icc c (c+H)) c) ∧
    (∀ j ≤ 4, iteratedDerivWithin j (fun v => r (toUV n (c,v))) (Icc c (c+H)) c =
      iteratedDerivWithin j (fun v => r₁ (c,v)) (Icc c (c+H)) c) ∧
    (∀ j ≤ 3, iteratedDerivWithin j ωC (Icc c (c+H)) c =
      iteratedDerivWithin j (fun v => Real.log (W₁ (c,v))) (Icc c (c+H)) c) ∧
    (iteratedDerivWithin 5 (fun v => r (toUV n (c,v))) (Icc c (c+H)) c -
        iteratedDerivWithin 5 (fun v => r₁ (c,v)) (Icc c (c+H)) c =
      (3*|Λ|/16)*ε*(2-ε)*b0c n^2/c^2 ∧
      iteratedDerivWithin 5 (fun v => r (toUV n (c,v))) (Icc c (c+H)) c ≠
        iteratedDerivWithin 5 (fun v => r₁ (c,v)) (Icc c (c+H)) c) := by
  intro c
  have mono := b0Mono_fromSolution_of_inputs hn hΛ huIn hV0 hsolution
  have heps : ε ∈ Ioo 0 (eps1 uIn) := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have heps1 : ε < 1 := hε.2.trans_le (min_le_right _ _)
  have hbetween := (bn01_between_iff huIn huIn1 heps.1).mpr heps.2
  have hc : c < 0 := hbetween.2
  obtain ⟨paper,derivV,mass⟩ := bn06_backgroundChart hn huIn hV0 hsolution.1
  have paper2 := GtMisc.gt19_solution_two paper
  have centre := bn06_backgroundCentreData paper2
    (fun t ht => by simpa only [toUV,b0VGamma] using (hsolution.2.2 t ht).1)
    (fun t ht => by
      rw [derivV (t,t) ⟨ht.1,le_rfl,ht.2⟩]
      exact (hsolution.2.2 t ht).2.2.2)
    (fun t ht => by
      rw [mass (t,t) ⟨ht.1,le_rfl,ht.2⟩]
      exact (hsolution.2.2 t ht).2.1)
    (fun t ht => by simpa only [toUV,b0VGamma] using (hsolution.2.2 t ht).2.2.1)
    (fun p hp => (mono p hp).2.2)
  obtain ⟨H,hH,hH1,hHc,localResult⟩ := bn06_localCompatibility
    (q := b0c n) (ε := ε) (cap := 1) hΛ hc one_pos hε.1
    (by linarith) (b0Par_c_pos n hn).ne'
  refine ⟨H,hH,hH1,hHc,?_⟩
  intro ωC hωC hω0 hRay
  have sub : centreTriangle c (c+H) ⊆ b0D uIn := by
    intro p hp
    exact ⟨hbetween.1.le.trans hp.1,hp.2.1,hp.2.2.trans_lt hHc⟩
  have hT := uniqueDiffOn_centreTriangle (by linarith : c < c+H)
  have solT := Model2.isDoubleNullSolution_mono paper2 sub hT
  have dataT := LocRi191.hasCenterData_restrict paper2 centre sub hT
  have smoothW : ContDiffOn ℝ ∞ (paperLapse n Ω2) (b0D uIn) :=
    contDiffOn_infty.mpr (fun k => (hsolution.2.1 k).1)
  have smoothR : ContDiffOn ℝ ∞ (fun p => r (toUV n p)) (b0D uIn) :=
    contDiffOn_infty.mpr (fun k => (hsolution.2.1 k).2.1)
  have smoothP : ContDiffOn ℝ ∞ (fun p => φ (toUV n p)) (b0D uIn) :=
    contDiffOn_infty.mpr (fun k => (hsolution.2.1 k).2.2)
  exact localResult (paperLapse n Ω2) (fun p => r (toUV n p)) (fun p => φ (toUV n p))
    solT dataT (smoothR.mono sub) (smoothW.mono sub) (smoothP.mono sub)
    (fun _ _ => rfl) (fun _ _ => rfl) hωC hω0 hRay


/-- Graph node BN-06: a single actual
background produced by landed B0-SOL satisfies every corner-compatibility
clause for every admissible epsilon. The source solution, its smooth
paper-chart fields and all centre clauses are retained for the SAME triple.
There is no named predecessor hypothesis. The cutoffs precede the cone,
background and epsilon, and the comparison reference is constructed. -/
theorem bn06_from_landed_solution (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω2 r φ : ℝ × ℝ → ℝ,
    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u)=0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u)=0 ∧
        φ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u)/
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2) ∧
    ∀ ε ∈ Ioo 0 (min (eps1 uIn) 1),
    let c := uEps ε
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧ c+H < 0 ∧
    ∀ ωC : ℝ → ℝ,
    ContDiffOn ℝ 3 ωC (Icc c (c+H)) → ωC c = 0 →
    (∀ v ∈ Icc c (c+H),
      derivWithin ωC (Icc c (c+H)) v *
        derivWithin (fun z => r (toUV n (c,z))) (Icc c (c+H)) v =
      iteratedDerivWithin 2 (fun z => r (toUV n (c,z))) (Icc c (c+H)) v +
        r (toUV n (c,v)) *
          (derivWithin (fun z => (1-ε)*φ (toUV n (c,z))) (Icc c (c+H)) v *
           derivWithin (fun z => (1-ε)*φ (toUV n (c,z))) (Icc c (c+H)) v)) →
    ∃ W₁ r₁ φ₁ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (centreTriangle c (c+H)) W₁ r₁ φ₁ ∧
      HasCenterData (centreTriangle c (c+H))
        (fun t => (1-ε)*(-b0c n*Real.log (-t))) W₁ r₁ φ₁ ∧
      ContDiffOn ℝ ∞ r₁ (centreTriangle c (c+H)) ∧
      ContDiffOn ℝ ∞ W₁ (centreTriangle c (c+H)) ∧
      ContDiffOn ℝ ∞ φ₁ (centreTriangle c (c+H)) ∧
    (∀ j ≤ 5, iteratedDerivWithin j (fun v => (1-ε)*φ (toUV n (c,v))) (Icc c (c+H)) c =
      iteratedDerivWithin j (fun v => φ₁ (c,v)) (Icc c (c+H)) c) ∧
    (∀ j ≤ 4, iteratedDerivWithin j (fun v => r (toUV n (c,v))) (Icc c (c+H)) c =
      iteratedDerivWithin j (fun v => r₁ (c,v)) (Icc c (c+H)) c) ∧
    (∀ j ≤ 3, iteratedDerivWithin j ωC (Icc c (c+H)) c =
      iteratedDerivWithin j (fun v => Real.log (W₁ (c,v))) (Icc c (c+H)) c) ∧
    (iteratedDerivWithin 5 (fun v => r (toUV n (c,v))) (Icc c (c+H)) c -
        iteratedDerivWithin 5 (fun v => r₁ (c,v)) (Icc c (c+H)) c =
      (3*|Λ|/16)*ε*(2-ε)*b0c n^2/c^2 ∧
      iteratedDerivWithin 5 (fun v => r (toUV n (c,v))) (Icc c (c+H)) c ≠
        iteratedDerivWithin 5 (fun v => r₁ (c,v)) (Icc c (c+H)) c) := by
  obtain ⟨U,Vstar,C_I,C_H,hU,hVstar,hCI,hCH,produce⟩ :=
    B0ChainANinth.b0Sol_source n hn Λ hΛ
  refine ⟨min U (1/2),Vstar,lt_min hU (by norm_num),hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hVstar
  obtain ⟨ΩI,rI,φI,ΩV,rV,φV,h31,h41,Ω2,r,φ,hs⟩ :=
    produce uIn V0 (hu.trans (min_le_left _ _)) huIn hV0 hVstar
  refine ⟨Ω2,r,φ,hs,?_⟩
  intro ε hε
  have huIn1 : -1 < uIn := by
    have hbound : |uIn| ≤ 1/2 := hu.trans (min_le_right _ _)
    linarith [neg_abs_le uIn]
  exact bn06_on_solution hn hΛ huIn huIn1 hV0 hε hs

end CriticalCollapse.BnChainA
