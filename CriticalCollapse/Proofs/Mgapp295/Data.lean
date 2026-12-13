module

public import CriticalCollapse.Proofs.Mgapp295.RadiusDatum
public import CriticalCollapse.Proofs.Mgapp295.DataLapse
public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.LocPos.DataMass

@[expose] public section
namespace CriticalCollapse.Mgapp295
open Set CextO

/-- Graph node MG-APP-DATA: the model-gauge
radius, scalar and forced lapse formulas specify exactly one set of
characteristic data on the source cone, with equality only on that cone. -/
theorem mgAppData_uniqueModelTrace (R : ℝ) (d : ℝ → ℝ) :
    ∃! trace : Icc 0 (2*R) → ℝ × ℝ × ℝ,
      ∀ v, trace v = ((v : ℝ)/2,d ((v : ℝ)/2),Elem.dataOmega2 R d ((v : ℝ)/2)) := by
  refine ⟨fun v => ((v : ℝ)/2,d ((v : ℝ)/2),Elem.dataOmega2 R d ((v : ℝ)/2)),
    fun _ => rfl,?_⟩
  intro trace htrace
  funext v
  exact htrace v

/-- Graph node MG-APP-DATA, model-facing
assembly: the radius/data and gauge/lapse predecessors identify the
actual C3 datum and prescribed lapse, with normalization one and the
same forced cone traces in every model development. No existence of
a development is assumed or asserted by this implication. -/
theorem mgAppData_of_inputs {n : ℕ} {Λ V0 ε : ℝ} {rbg φbg : ℝ × ℝ → ℝ}
    {Lbar Linterior : ℝ → ℝ}
    (hΛ : Λ < 0)
    (MG_APP_DATA_radius_map_data :
      StrictMonoOn (fun V => rbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) ∧
      ContDiffOn ℝ 4 (fun V => rbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) ∧
      (fun V => rbg (Elem.uEps ε,V)) '' forwardConeInterval n V0 ε =
        Icc 0 (forwardRadius rbg V0 ε) ∧
      ContDiffOn ℝ 4 (forwardAreaInverse n rbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)) ∧
      (∀ V ∈ forwardConeInterval n V0 ε,
        forwardAreaInverse n rbg V0 ε (rbg (Elem.uEps ε,V)) = V) ∧
      ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)))
    (MG_APP_DATA_gauge_lapse :
      (∀ V ∈ forwardConeInterval n V0 ε,
        Lbar V = 2 * derivWithin (fun W => rbg (Elem.uEps ε,W))
          (forwardConeInterval n V0 ε) V *
          Elem.dataOmega2 (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
            (rbg (Elem.uEps ε,V))) ∧
      Linterior (Elem.uEps ε) = 1 ∧
      ContDiffOn ℝ 3 Lbar (forwardConeInterval n V0 ε)) :
    ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)) ∧
    (∀ V ∈ forwardConeInterval n V0 ε,
      let vmodel := 2 * rbg (Elem.uEps ε,V)
      rbg (Elem.uEps ε,V) = vmodel/2 ∧
      (1-ε)*φbg (Elem.uEps ε,V) = forwardDatum n rbg φbg V0 ε (vmodel/2) ∧
      Lbar V = 2 * derivWithin (fun W => rbg (Elem.uEps ε,W))
        (forwardConeInterval n V0 ε) V *
        Elem.dataOmega2 (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε) (vmodel/2)) ∧
    (∃! trace : Icc 0 (2*forwardRadius rbg V0 ε) → ℝ × ℝ × ℝ,
      ∀ v, trace v = ((v : ℝ)/2,forwardDatum n rbg φbg V0 ε ((v : ℝ)/2),
        Elem.dataOmega2 (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε) ((v : ℝ)/2))) ∧
    Linterior (Elem.uEps ε) = 1 ∧
    Elem.dataOmega2 (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε) 0 = 1 ∧
    (∀ (k : ℕ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment k Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε) D Ω r φ →
      ∀ v ∈ Icc 0 (2 * forwardRadius rbg V0 ε),
        r (0,v) = v/2 ∧ φ (0,v) = forwardDatum n rbg φbg V0 ε (v/2) ∧
        Ω (0,v) = Elem.dataOmega2 (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε) (v/2) ∧
        hawkingMass Λ D Ω r (0,v) =
          Elem.dataMass Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε) (v/2)) ∧
    ContDiffOn ℝ 3 Lbar (forwardConeInterval n V0 ε) ∧
    (∀ (k : ℕ) (f fi g gi : ℝ → ℝ) (I I' J J' : Set ℝ) (Db D : Set (ℝ × ℝ))
      (Ωb rb φb Ω r φ : ℝ × ℝ → ℝ),
      DoubleNull.IsNullReparam (k+1) f fi g gi I I' J J' Db D →
      (∀ q ∈ Db, r (f q.1,g q.2) = rb q) →
      (∀ q ∈ Db, φ (f q.1,g q.2) = φb q) →
      (∀ q ∈ Db, Ω (f q.1,g q.2) = Ωb q / (derivWithin f I q.1 * derivWithin g J q.2)) →
      IsDoubleNullSolution k Λ Db Ωb rb φb →
      ∀ q ∈ Db, hawkingMass Λ D Ω r (f q.1,g q.2) = hawkingMass Λ Db Ωb rb q) := by
  have hd := MG_APP_DATA_radius_map_data.2.2.2.2.2
  refine ⟨hd,?_,mgAppData_uniqueModelTrace _ _,MG_APP_DATA_gauge_lapse.2.1,by simp [Elem.dataOmega2],?_,
    MG_APP_DATA_gauge_lapse.2.2,?_⟩
  · intro V hV
    dsimp only
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    refine ⟨rfl,?_,MG_APP_DATA_gauge_lapse.1 V hV⟩
    unfold forwardDatum
    rw [MG_APP_DATA_radius_map_data.2.2.2.2.1 V hV]
  · intro k D Ω r φ hdev v hv
    have htrace := Gt06b.gt06_coneRadiusAndScalar hdev (p := (0,v)) ⟨rfl,hv⟩
    have hmass := LocPos.mgDataMass hΛ hd hdev hv
    exact ⟨htrace.1,htrace.2,hmass.1,hmass.2.2⟩
  · intro k f fi g gi I I' J J' Db D Ωb rb φb Ω r φ hmap hr hφ hΩ hsol q hq
    exact (DoubleNull.hawkingMass_sign_reparam hmap hr hφ hΩ hsol hq).1

/-- Graph node MG-APP-DATA, Hawking mass clause:
the identified null reparametrization preserves the actual frozen Hawking
mass. The covariance proof is the landed GT-32, including within-domain
partials on both source domains. -/
theorem mgAppData_massGaugeInvariant {k : ℕ} {Λ : ℝ}
    {f fi g gi : ℝ → ℝ} {I I' J J' : Set ℝ} {Db D : Set (ℝ × ℝ)}
    {Ωb rb φb Ω r φ : ℝ × ℝ → ℝ}
    (hmap : DoubleNull.IsNullReparam (k+1) f fi g gi I I' J J' Db D)
    (hr : ∀ q ∈ Db, r (f q.1,g q.2) = rb q)
    (hφ : ∀ q ∈ Db, φ (f q.1,g q.2) = φb q)
    (hΩ : ∀ q ∈ Db, Ω (f q.1,g q.2) =
      Ωb q / (derivWithin f I q.1 * derivWithin g J q.2))
    (hsol : IsDoubleNullSolution k Λ Db Ωb rb φb) :
    ∀ q ∈ Db, hawkingMass Λ D Ω r (f q.1,g q.2) = hawkingMass Λ Db Ωb rb q :=
  fun _ hq => (DoubleNull.hawkingMass_sign_reparam hmap hr hφ hΩ hsol hq).1

/-- Graph node MG-APP-DATA (arXiv v1 L.2379–2387):
on the positive metric branch, C3 regularity of the squared lapse gives
C3 regularity of the source unsquared lapse, within the same domain. -/
theorem mgAppData_unsquaredLapse {S : Set ℝ} {L : ℝ → ℝ}
    (hL : ContDiffOn ℝ 3 L S) (hpos : ∀ x ∈ S, 0 < L x) :
    ContDiffOn ℝ 3 (fun x => Real.sqrt (L x)) S :=
  hL.sqrt (fun x hx => (hpos x hx).ne')

end CriticalCollapse.Mgapp295
