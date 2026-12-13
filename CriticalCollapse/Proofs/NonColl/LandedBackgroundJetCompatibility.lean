module

public import CriticalCollapse.Proofs.NonColl.ConstructedJetCompatibility
public import CriticalCollapse.Proofs.Prio9.BackgroundChart
public import CriticalCollapse.Proofs.Prio9.BackgroundCentre
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.BnChainA.CornerFromLandedSolution

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.NonColl
open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem CentreExt Prio9
open scoped ContDiff

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(Definition 6.1, source background chart): derive the all-orders smooth
paper solution and every normalized centre-data clause from the complete
source solution, smooth paper fields and source axis clauses for one triple.
This is an analytic chart calculation, instantiated below by landed B0-SOL. -/
theorem nonCollapsingDataDefinition_smoothPaperBackground
    {n : ℕ} (hn : 4 ≤ n) {Λ uIn V0 : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
    (hs : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u)=0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u)=0 ∧
        φ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u)/
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2) :
    (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (b0D uIn)
      (paperLapse n Ω2) (fun p => r (toUV n p)) (fun p => φ (toUV n p))) ∧
    HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n Ω2)
      (fun p => r (toUV n p)) (fun p => φ (toUV n p)) := by
  have mono := b0Mono_fromSolution_of_inputs hn hΛ huIn hV0 hs
  obtain ⟨paper,derivV,mass⟩ := bn06_backgroundChart hn huIn hV0 hs.1
  have paper2 := GtMisc.gt19_solution_two paper
  have centre := bn06_backgroundCentreData paper2
    (fun s h => by simpa only [toUV,b0VGamma] using (hs.2.2 s h).1)
    (fun s h => by
      rw [derivV (s,s) ⟨h.1,le_rfl,h.2⟩]
      exact (hs.2.2 s h).2.2.2)
    (fun s h => by
      rw [mass (s,s) ⟨h.1,le_rfl,h.2⟩]
      exact (hs.2.2 s h).2.1)
    (fun s h => by simpa only [toUV,b0VGamma] using (hs.2.2 s h).2.2.1)
    (fun p hp => (mono p hp).2.2)
  have hsPaper : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (b0D uIn)
      (paperLapse n Ω2) (fun p => r (toUV n p)) (fun p => φ (toUV n p)) := by
    intro k hk
    exact ⟨hk,paper.2.1,(hs.2.1 k).1,(hs.2.1 (k+1)).2.1,
      (hs.2.1 k).2.2,paper.2.2.2.2.2⟩
  exact ⟨hsPaper,centre⟩

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(arXiv v1 L.2439--2382): complete source-background application for one
fixed cone and every allowed epsilon. All paper-chart normalization and
restriction are derived from the complete source SOL clauses; only
source cone ranges and parameters are additional inputs. -/
theorem nonCollapsingDataDefinition_jetCompatibility_onSource
    {n : ℕ} (hn : 4 ≤ n) {Λ uIn V0 : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) (huIn1 : -1 < uIn) (hV0 : 0 < V0)
    (hs : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u)=0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u)=0 ∧
        φ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u)/
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2) :
    ∀ ε ∈ Ioo 0 (min (eps1 uIn) 1),
    let t := uEps ε
    ∃ w : ℝ → ℝ, ContDiffOn ℝ 3 w (Icc t (t/2)) ∧
      (∀ v ∈ Icc t (t/2), 0 < w v) ∧ w t = 1 ∧
      (∀ v ∈ Icc t (t/2),
        HasDerivWithinAt (fun s => Real.log ((w s)^2))
          ((derivWithin (derivWithin (fun s => r (toUV n (t,s))) (Icc t (t/2))) (Icc t (t/2)) v +
            r (toUV n (t,v))*((1-ε)*derivWithin (fun s => φ (toUV n (t,s))) (Icc t (t/2)) v)^2) /
              derivWithin (fun s => r (toUV n (t,s))) (Icc t (t/2)) v) (Icc t (t/2)) v) ∧
      (∀ other : ℝ → ℝ, (∀ v ∈ Icc t (t/2), 0 < other v) → other t = 1 →
        (∀ v ∈ Icc t (t/2),
          HasDerivWithinAt (fun s => Real.log ((other s)^2))
            ((derivWithin (derivWithin (fun s => r (toUV n (t,s))) (Icc t (t/2))) (Icc t (t/2)) v +
              r (toUV n (t,v))*((1-ε)*derivWithin (fun s => φ (toUV n (t,s))) (Icc t (t/2)) v)^2) /
                derivWithin (fun s => r (toUV n (t,s))) (Icc t (t/2)) v) (Icc t (t/2)) v) →
        EqOn other w (Icc t (t/2))) ∧
    ∃ δ ∈ Ioc (0:ℝ) (min (t-uIn) (t/2-t)), ∃ W R F : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (Geom.kM (t-δ) t (t+δ)) W R F ∧
      HasCenterData (Geom.kM (t-δ) t (t+δ))
        (fun s => (1-ε)*phiCenterLog (b0c n) s) W R F ∧
      (∀ v ∈ Icc t (t+δ), W (t,v) = (w v)^2 ∧
        R (t,v) = r (toUV n (t,v)) ∧ F (t,v) = (1-ε)*φ (toUV n (t,v))) ∧
      (∀ i j, i+j ≤ 3 →
        Tendsto (fun v => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] F)) (t,v))
          (𝓝[Icc t (t+δ)] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] F)) (t,t))) ∧
        Tendsto (fun u => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] F)) (u,u))
          (𝓝[Icc (t-δ) t] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] F)) (t,t)))) ∧
      (∀ i j, i+j ≤ 3 →
        Tendsto (fun v => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] (fun p => Real.sqrt (W p)))) (t,v))
          (𝓝[Icc t (t+δ)] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] (fun p => Real.sqrt (W p)))) (t,t))) ∧
        Tendsto (fun u => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] (fun p => Real.sqrt (W p)))) (u,u))
          (𝓝[Icc (t-δ) t] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] (fun p => Real.sqrt (W p)))) (t,t)))) ∧
      (∀ i j, i+j ≤ 4 →
        Tendsto (fun v => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] R)) (t,v))
          (𝓝[Icc t (t+δ)] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] R)) (t,t))) ∧
        Tendsto (fun u => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] R)) (u,u))
          (𝓝[Icc (t-δ) t] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] R)) (t,t)))) ∧
      (∀ η ∈ Ioc (0:ℝ) δ, ¬ ∃ W' R' F' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 4 Λ (Geom.kM (t-η) t (t+η)) W' R' F' ∧
        HasCenterData (Geom.kM (t-η) t (t+η))
          (fun s => (1-ε)*phiCenterLog (b0c n) s) W' R' F' ∧
        (∀ v ∈ Icc t (t+η), R' (t,v) = r (toUV n (t,v)))) := by
  obtain ⟨hsPaper,centre⟩ :=
    nonCollapsingDataDefinition_smoothPaperBackground hn hΛ huIn hV0 hs
  intro ε hε t
  have heps : ε ∈ Ioo 0 (eps1 uIn) := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have hbetween := (bn01_between_iff huIn huIn1 heps.1).mpr heps.2
  have ht : t < 0 := hbetween.2
  have htop : t/2 < 0 := by linarith
  have hat : uIn < t := hbetween.1
  have htb : t < t/2 := by linarith
  have sub : centreTriangle uIn (t/2) ⊆ b0D uIn :=
    fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans_lt htop⟩
  have hT : UniqueDiffOn ℝ (centreTriangle uIn (t/2)) :=
    uniqueDiffOn_centreTriangle (hat.trans htb)
  have hsT : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle uIn (t/2))
      (paperLapse n Ω2) (fun p => r (toUV n p)) (fun p => φ (toUV n p)) :=
    fun k hk => Model2.isDoubleNullSolution_mono (hsPaper k hk) sub hT
  have dataT := LocRi191.hasCenterData_restrict (hsPaper 2 (by norm_num)) centre sub hT
  exact nonCollapsingDataDefinition_constructedJetCompatibility
    (a := uIn) (t := t) (b := t/2) (Λ := Λ) (c := b0c n) (ε := ε)
    (Ω := paperLapse n Ω2) (r := fun p => r (toUV n p)) (φ := fun p => φ (toUV n p))
    hat htb htop hΛ (b0Par_c_pos n hn).ne' hε.1
      (lt_trans (hε.2.trans_le (min_le_right _ _)) (by norm_num)) hsT dataT


/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(arXiv v1 L.2439--2382): instantiate all mixed corner limits and the C4
obstruction on ONE actual background constructed from the landed B0-SOL
export. Only n >= 4 and negative Lambda are inputs. Uniform cone cutoffs
precede the cone, background and epsilon; every epsilon uses the same
background. The full source solution, paper regularity and centre clauses
are retained for that triple. The physical cone lapse, its Ray equation
and uniqueness, and the mixed realization are constructed internally. -/
theorem nonCollapsingDataDefinition_jetCompatibility_fromLandedBackground
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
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
    let t := uEps ε
    ∃ w : ℝ → ℝ, ContDiffOn ℝ 3 w (Icc t (t/2)) ∧
      (∀ v ∈ Icc t (t/2), 0 < w v) ∧ w t = 1 ∧
      (∀ v ∈ Icc t (t/2),
        HasDerivWithinAt (fun s => Real.log ((w s)^2))
          ((derivWithin (derivWithin (fun s => r (toUV n (t,s))) (Icc t (t/2))) (Icc t (t/2)) v +
            r (toUV n (t,v))*((1-ε)*derivWithin (fun s => φ (toUV n (t,s))) (Icc t (t/2)) v)^2) /
              derivWithin (fun s => r (toUV n (t,s))) (Icc t (t/2)) v) (Icc t (t/2)) v) ∧
      (∀ other : ℝ → ℝ, (∀ v ∈ Icc t (t/2), 0 < other v) → other t = 1 →
        (∀ v ∈ Icc t (t/2),
          HasDerivWithinAt (fun s => Real.log ((other s)^2))
            ((derivWithin (derivWithin (fun s => r (toUV n (t,s))) (Icc t (t/2))) (Icc t (t/2)) v +
              r (toUV n (t,v))*((1-ε)*derivWithin (fun s => φ (toUV n (t,s))) (Icc t (t/2)) v)^2) /
                derivWithin (fun s => r (toUV n (t,s))) (Icc t (t/2)) v) (Icc t (t/2)) v) →
        EqOn other w (Icc t (t/2))) ∧
    ∃ δ ∈ Ioc (0:ℝ) (min (t-uIn) (t/2-t)), ∃ W R F : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (Geom.kM (t-δ) t (t+δ)) W R F ∧
      HasCenterData (Geom.kM (t-δ) t (t+δ))
        (fun s => (1-ε)*phiCenterLog (b0c n) s) W R F ∧
      (∀ v ∈ Icc t (t+δ), W (t,v) = (w v)^2 ∧
        R (t,v) = r (toUV n (t,v)) ∧ F (t,v) = (1-ε)*φ (toUV n (t,v))) ∧
      (∀ i j, i+j ≤ 3 →
        Tendsto (fun v => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] F)) (t,v))
          (𝓝[Icc t (t+δ)] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] F)) (t,t))) ∧
        Tendsto (fun u => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] F)) (u,u))
          (𝓝[Icc (t-δ) t] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] F)) (t,t)))) ∧
      (∀ i j, i+j ≤ 3 →
        Tendsto (fun v => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] (fun p => Real.sqrt (W p)))) (t,v))
          (𝓝[Icc t (t+δ)] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] (fun p => Real.sqrt (W p)))) (t,t))) ∧
        Tendsto (fun u => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] (fun p => Real.sqrt (W p)))) (u,u))
          (𝓝[Icc (t-δ) t] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] (fun p => Real.sqrt (W p)))) (t,t)))) ∧
      (∀ i j, i+j ≤ 4 →
        Tendsto (fun v => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] R)) (t,v))
          (𝓝[Icc t (t+δ)] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] R)) (t,t))) ∧
        Tendsto (fun u => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] R)) (u,u))
          (𝓝[Icc (t-δ) t] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] R)) (t,t)))) ∧
      (∀ η ∈ Ioc (0:ℝ) δ, ¬ ∃ W' R' F' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 4 Λ (Geom.kM (t-η) t (t+η)) W' R' F' ∧
        HasCenterData (Geom.kM (t-η) t (t+η))
          (fun s => (1-ε)*phiCenterLog (b0c n) s) W' R' F' ∧
        (∀ v ∈ Icc t (t+η), R' (t,v) = r (toUV n (t,v)))) := by
  obtain ⟨U,Vstar,hU,hVstar,produce⟩ :=
    BnChainA.bn06_from_landed_solution n hn Λ hΛ
  refine ⟨min U (1/2),Vstar,lt_min hU (by norm_num),hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hVstar
  obtain ⟨Ω2,r,φ,hs,_⟩ :=
    produce uIn V0 (hu.trans (min_le_left _ _)) huIn hV0 hVstar
  have huIn1 : -1 < uIn := by
    have hbound : |uIn| ≤ 1/2 := hu.trans (min_le_right _ _)
    linarith [neg_abs_le uIn]
  exact ⟨Ω2,r,φ,hs,
    nonCollapsingDataDefinition_jetCompatibility_onSource hn hΛ huIn huIn1 hV0 hs⟩

end CriticalCollapse.NonColl
