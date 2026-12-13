module

public import CriticalCollapse.Proofs.Data223.Edges
public import CriticalCollapse.Proofs.Data223.Positivity

@[expose] public section
namespace CriticalCollapse.Data223
open Set C3xCont212 LocRi191 GtCore148 P52gData

/-- Source main-2026-12-04.tex L1954–1956: the one-sided background
V-jet at `(-epsilon,0)`. The arbitrary width `S>0` represents its closed
one-sided neighbourhood. -/
noncomputable def backgroundJet (S ε : ℝ) (f : ℝ × ℝ → ℝ) (j : ℕ) : ℝ :=
  iteratedDerivWithin j (fun V => f (-ε,V)) (Icc (-S) 0) 0

/-- Graph node P:data-on-v-0-ext (L1954–1964): the slice jets
used in the data are exactly the frozen within-domain partial V jets on
the one-sided background rectangle, at every available classical order. -/
theorem backgroundJet_eq_partialV {N j : ℕ} {uIn ε S : ℝ}
    {f : ℝ × ℝ → ℝ} (hab : uIn < -ε) (hS : 0 < S)
    (hQ : UniqueDiffOn ℝ (Icc uIn (-ε) ×ˢ Icc (-S) 0))
    (hf : ContDiffOn ℝ N f (Icc uIn (-ε) ×ˢ Icc (-S) 0)) (hj : j ≤ N) :
    backgroundJet S ε f j =
      ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] f) (-ε,0) := by
  exact (GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc (by linarith)) hQ
    ⟨hab.le, le_rfl⟩ j (hf.of_le (by exact_mod_cast hj)) 0
    ⟨by linarith, le_rfl⟩).symm

/-- Source main-2026-12-04.tex L1951–1964: the characteristic datum on
the union of the two source segments. The two expressions agree at their
corner once the radius initial value is imposed. -/
noncomputable def auxiliaryDatum (k : ℕ) (ε S : ℝ)
    (Ω2 r φ : ℝ × ℝ → ℝ) (y : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  rectangleDatum (-ε) (backgroundTrace Ω2 r φ)
    (outgoingTrace k (backgroundJet S ε (fun p => Real.log (Ω2 p)))
      (backgroundJet S ε φ) y) p

/-- Graph node P:data-on-v-0-ext (L1951–1964): the prescribed union datum
has exactly the background values on the ingoing segment and the Taylor
and radius values on the outgoing segment, including their common corner. -/
theorem auxiliaryDatum_traces {k : ℕ} {ε S : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    {y : ℝ → ℝ} (hy0 : y 0 = r (-ε,0)) :
    (∀ u : ℝ, auxiliaryDatum k ε S Ω2 r φ y (u,0) = backgroundTrace Ω2 r φ u) ∧
    (∀ V : ℝ, auxiliaryDatum k ε S Ω2 r φ y (-ε,V) =
      outgoingTrace k (backgroundJet S ε (fun p => Real.log (Ω2 p)))
        (backgroundJet S ε φ) y V) := by
  constructor
  · intro u
    by_cases hu : u = -ε
    · subst u
      simp only [auxiliaryDatum, rectangleDatum, ite_true, backgroundTrace,
        outgoingTrace, taylorPoly_zero, backgroundJet, iteratedDerivWithin_zero, hy0]
    · simp only [auxiliaryDatum, rectangleDatum, hu, ite_false]
  · intro V
    exact ite_eq_left rfl

/-- Source main-2026-12-04.tex L1966 and L1984;:
the source auxiliary solution on its backward domain of existence, using
the development carrier with the prescribed source datum. -/
abbrev AuxiliaryDevelopment (k : ℕ) (Λ uIn ε T S : ℝ)
    (Ω2 r φ : ℝ × ℝ → ℝ) (y : ℝ → ℝ) :=
  BackwardDevelopment k Λ (Geom.kR uIn (-ε) 0 T) (Geom.dataR uIn (-ε) 0 T)
    ∅ (fun _ => 0)
    (fun p => Real.exp (auxiliaryDatum k ε S Ω2 r φ y p).2.1)
    (fun p => (auxiliaryDatum k ε S Ω2 r φ y p).1)
    (fun p => (auxiliaryDatum k ε S Ω2 r φ y p).2.2)

/-- Graph node P:data-on-v-0-ext (L1951–1964): construction of both
classical characteristic data edges, corner agreement, both Ray equations,
and the unique C^(k+1) radius datum. This part needs no smallness of the
background cone, epsilon, Taylor coefficients, or outgoing length. -/
theorem dataOnV0Ext_characteristicData {k : ℕ} {Λ uIn ε T S : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hab : uIn < -ε) (hS : 0 < S) (hT : 0 < T)
    (hs : IsDoubleNullSolution k Λ (Icc uIn (-ε) ×ˢ Icc (-S) 0) Ω2 r φ) :
    ∃ y : ℝ → ℝ,
      ContDiffOn ℝ k (backgroundTrace Ω2 r φ) (Icc uIn (-ε)) ∧
      ContDiffOn ℝ (k+1 : ℕ) (fun u => r (u,0)) (Icc uIn (-ε)) ∧
      ContDiffOn ℝ k
        (outgoingTrace k (backgroundJet S ε (fun p => Real.log (Ω2 p)))
          (backgroundJet S ε φ) y) (Icc 0 T) ∧
      ContDiffOn ℝ (k+1 : ℕ) y (Icc 0 T) ∧
      backgroundTrace Ω2 r φ (-ε) =
        outgoingTrace k (backgroundJet S ε (fun p => Real.log (Ω2 p)))
          (backgroundJet S ε φ) y 0 ∧
      (∀ u ∈ Icc uIn (-ε), edgeRay (Icc uIn (-ε)) (backgroundTrace Ω2 r φ) u = 0) ∧
      (∀ V ∈ Icc 0 T, edgeRay (Icc 0 T)
        (outgoingTrace k (backgroundJet S ε (fun p => Real.log (Ω2 p)))
          (backgroundJet S ε φ) y) V = 0) ∧
      y 0 = r (-ε,0) ∧ derivWithin y (Icc 0 T) 0 = backgroundJet S ε r 1 ∧
      (∀ V ∈ Icc 0 T,
        derivWithin (derivWithin y (Icc 0 T)) (Icc 0 T) V =
          deriv (Ode.taylorPoly k (backgroundJet S ε (fun p => Real.log (Ω2 p)))) V *
            derivWithin y (Icc 0 T) V -
          (deriv (Ode.taylorPoly k (backgroundJet S ε φ)) V)^2 * y V) ∧
      (∀ z : ℝ → ℝ, ContDiffOn ℝ (k+1 : ℕ) z (Icc 0 T) →
        z 0 = r (-ε,0) → derivWithin z (Icc 0 T) 0 = backgroundJet S ε r 1 →
        (∀ V ∈ Icc 0 T,
          derivWithin (derivWithin z (Icc 0 T)) (Icc 0 T) V =
            deriv (Ode.taylorPoly k (backgroundJet S ε (fun p => Real.log (Ω2 p)))) V *
              derivWithin z (Icc 0 T) V -
            (deriv (Ode.taylorPoly k (backgroundJet S ε φ)) V)^2 * z V) →
        EqOn z y (Icc 0 T)) := by
  obtain ⟨y, _, hy, hy0, hy1, heq, huniq⟩ :=
    Ode.dataOnV0Ext_radiusOde k (backgroundJet S ε (fun p => Real.log (Ω2 p)))
      (backgroundJet S ε φ) hT (r (-ε,0)) (backgroundJet S ε r 1)
  obtain ⟨hBk, hBr, hRayB⟩ := backgroundTrace_facts hab hS hs
  obtain ⟨hLk, hRayL⟩ := outgoingTrace_facts hT _ _ y hy heq
  refine ⟨y, hBk, hBr, hLk, hy, ?_, hRayB, hRayL, hy0, hy1, heq, ?_⟩
  · simp only [backgroundTrace, outgoingTrace, taylorPoly_zero, backgroundJet,
      iteratedDerivWithin_zero, hy0]
  · intro z hz hz0 hz1 hzeq
    exact huniq z (hz.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega)))
      ((hz.derivWithin (uniqueDiffOn_Icc hT) (m := 1) (by
        exact_mod_cast (show 1+1 ≤ k+1 by have := hs.1; omega))).differentiableOn
        (by norm_num)) hz0 hz1 hzeq

/-- Graph node P:data-on-v-0-ext, small-cone intermediate
(main-2026-12-04.tex L1948–1967; Prop 5.1 L1833–1859):
under the explicitly quantified small-cone restrictions, for every epsilon in the prescribed interval,
the background ingoing data and outgoing Taylor data with the unique
C^(k+1) radius ODE solution determine a unique maximal C^k auxiliary
solution near both full data edges. The solution lies in the exterior
rectangle. Constants are chosen before epsilon and the background; the
standing bound `C_H` and positive `kappa_(Lambda,n)` are made explicit.
Only H5, H7, H3 and H12 of the standing estimates are needed.
The compact one-sided background rectangle is a local representative of
the background's classical extension to the compact ingoing segment. -/
theorem dataOnV0Ext_of_smallBackground (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (κ C_H : ℝ) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    let w : ℝ := Elem.b0c n ^ 2 + 1
    let δ : ℝ := 2 - Elem.b0alpha n
    ∃ U : ℝ, 0 < U ∧ U ≤ 1 ∧
      ∀ uIn : ℝ, -uIn ≤ U → ∀ ε : ℝ, 0 < ε → ε < -uIn →
      ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ S : ℝ, 0 < S →
      ∀ (Λ : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution k Λ (Icc uIn (-ε) ×ˢ Icc (-S) 0) Ω2 r φ →
      (∀ u ∈ Icc uIn (-ε), |r (u,0) + u/2| ≤ C_H * (-u) ^ (w+1)) →
      |backgroundJet S ε r 1 - (κ/2) * ε ^ (w+1)| ≤
        C_H * ε ^ (w+1) * ε ^ δ →
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |backgroundJet S ε (fun p => Real.log (Ω2 p)) j| ≤ C_H * ε ^ ((j : ℝ)*w)) →
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |backgroundJet S ε φ j| ≤ C_H * ε ^ ((j : ℝ)*w)) →
      ∃ y : ℝ → ℝ, ∃ m : AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y,
        ContDiffOn ℝ k (backgroundTrace Ω2 r φ) (Icc uIn (-ε)) ∧
        (∀ u ∈ Icc uIn (-ε), m.radius (u,0) = r (u,0) ∧
          m.lapse (u,0) = Ω2 (u,0) ∧ m.scalar (u,0) = φ (u,0)) ∧
        ContDiffOn ℝ k
          (outgoingTrace k (backgroundJet S ε (fun p => Real.log (Ω2 p)))
            (backgroundJet S ε φ) y) (Icc 0 T) ∧
        (∀ V ∈ Icc 0 T,
          m.scalar (-ε,V) = Ode.taylorPoly k (backgroundJet S ε φ) V ∧
          Real.log (m.lapse (-ε,V)) =
            Ode.taylorPoly k (backgroundJet S ε (fun p => Real.log (Ω2 p))) V ∧
          m.radius (-ε,V) = y V) ∧
        ContDiffOn ℝ (k+1 : ℕ) y (Icc 0 T) ∧
        y 0 = r (-ε,0) ∧ derivWithin y (Icc 0 T) 0 = backgroundJet S ε r 1 ∧
        (∀ V ∈ Icc 0 T,
          derivWithin (derivWithin y (Icc 0 T)) (Icc 0 T) V =
            deriv (Ode.taylorPoly k (backgroundJet S ε (fun p => Real.log (Ω2 p)))) V *
              derivWithin y (Icc 0 T) V -
            (deriv (Ode.taylorPoly k (backgroundJet S ε φ)) V)^2 * y V) ∧
        (∀ z : ℝ → ℝ, ContDiffOn ℝ (k+1 : ℕ) z (Icc 0 T) →
          z 0 = r (-ε,0) → derivWithin z (Icc 0 T) 0 = backgroundJet S ε r 1 →
          (∀ V ∈ Icc 0 T,
            derivWithin (derivWithin z (Icc 0 T)) (Icc 0 T) V =
              deriv (Ode.taylorPoly k (backgroundJet S ε (fun p => Real.log (Ω2 p)))) V *
                derivWithin z (Icc 0 T) V -
              (deriv (Ode.taylorPoly k (backgroundJet S ε φ)) V)^2 * z V) →
          EqOn z y (Icc 0 T)) ∧
        IsDoubleNullSolution k Λ m.domain m.lapse m.radius m.scalar ∧
        m.domain ⊆ Icc uIn (-ε) ×ˢ Icc 0 T ∧
        (∃ aL > 0, ∃ aB > 0, rectangleCollar uIn (-ε) 0 T (-ε-aL) aB ⊆ m.domain) ∧
        IsMaximalBackwardDevelopment m ∧
        (∀ d : AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y,
          d.domain ⊆ m.domain ∧ EqOn m.lapse d.lapse d.domain ∧
            EqOn m.radius d.radius d.domain ∧ EqOn m.scalar d.scalar d.domain) ∧
        (∀ d : AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y,
          IsMaximalBackwardDevelopment d → d.domain = m.domain ∧
            EqOn d.lapse m.lapse d.domain ∧ EqOn d.radius m.radius d.domain ∧
            EqOn d.scalar m.scalar d.domain) := by
  dsimp only
  have hp := datar_parameter_range hn
  obtain ⟨UL, hUL, hUL1, hposL⟩ := outgoing_radius_positive k (by omega)
    hp.1 (by linarith : 0 ≤ C_H) hκ hp.2.1.le hp.2.2.le
  obtain ⟨UB, hUB, _, hposB⟩ := background_radius_positive (C_H := C_H) hp.1
  refine ⟨min UL UB, lt_min hUL hUB, (min_le_left _ _).trans hUL1, ?_⟩
  intro uIn huIn ε hε hεin T hT hT1 S hS Λ Ω2 r φ hs h5 h7 hω hφ
  have hab : uIn < -ε := by linarith
  have hεU : ε ≤ UL := (le_of_lt hεin).trans (huIn.trans (min_le_left _ _))
  let cΩ := backgroundJet S ε (fun p => Real.log (Ω2 p))
  let cφ := backgroundJet S ε φ
  obtain ⟨y, _, _, _, hy, _, _, _, hy0, hy1, heq, huniq⟩ :=
    dataOnV0Ext_characteristicData hab hS hT hs
  let d : EdgeCoefficients k ε (Elem.b0c n ^ 2 + 1) C_H :=
    { logLapse := cΩ, scalar := cφ, logLapse_bound := hω, scalar_bound := hφ }
  let e : RadiusEdge d T := ⟨y, hy, heq⟩
  have h5corner : |r (-ε,0) - ε/2| ≤ C_H * ε ^ (Elem.b0c n ^ 2 + 1 + 1) := by
    simpa only [neg_neg, neg_div, sub_eq_add_neg] using h5 (-ε) ⟨hab.le, le_rfl⟩
  have hL : ∀ V ∈ Icc 0 T, 0 < y V := by
    intro V hV
    have h := hposL ε hε hεU T hT hT1 d e (by simpa only [e, hy0] using h5corner)
      (by simpa only [e, hy1] using h7) V hV
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < ε/4) h
  have hB : ∀ u ∈ Icc uIn (-ε), 0 < r (u,0) := by
    intro u hu
    have hu0 : u < 0 := by linarith [hu.2]
    have huU : -u ≤ UB := by linarith [hu.1, huIn.trans (min_le_right UL UB)]
    exact lt_of_lt_of_le (div_pos (neg_pos.mpr hu0) (by norm_num : (0 : ℝ) < 4))
      (hposB u hu0 huU (r (u,0)) (h5 u hu))
  have hdata := rectangleData_of_radius hab hS hT hs cΩ cφ y
    (by rfl) (by rfl) hy hy0 heq hB hL
  obtain ⟨m, hsol, hsub, hcollar, htraceB, htraceL, _, hmax, hall, hunique⟩ :=
    Aux219.dataOnV0Ext_auxSolutionExistenceUniqueness hdata
  refine ⟨y, m, hdata.bottom, ?_, hdata.left, ?_, hy, hy0, hy1, heq, huniq,
    hsol, hsub, hcollar, hmax, hall, hunique⟩
  · intro u hu
    obtain ⟨hr, hΩ, hφ⟩ := htraceB u hu
    refine ⟨hr, ?_, hφ⟩
    have hΩpos := hs.2.2.2.2.2.1 (u,0) ⟨hu, by constructor <;> linarith⟩
    simpa only [backgroundTrace, Real.exp_log hΩpos] using hΩ
  · intro V hV
    obtain ⟨hr, hΩ, hφ⟩ := htraceL V hV
    refine ⟨hφ, ?_, hr⟩
    rw [hΩ]
    exact Real.log_exp _
end CriticalCollapse.Data223
