module

public import CriticalCollapse.Proofs.MgEndA.Lapse
public import CriticalCollapse.Proofs.MgEndA.RadiusCharts
public import CriticalCollapse.Proofs.Mgapp295.Data

@[expose] public section
namespace CriticalCollapse.MgEndA
open Set Filter Topology B0 DoubleNull Elem CextO

section
variable {n : ℕ} {Λ κ uIn V0 ε : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hn : 4 ≤ n) (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
variable
    (hB0Sol :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hB0Extpos : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))

include hn hΛ huIn hV0 hB0Sol hB0Extpos


/-- Graph node MG-APP-DATA: the actual Def.6.1
prescriptions give C3 model data on the entire area interval, exactly one
model trace, both source lapse identifications, normalization and C3 lapse,
the forced traces in every development, and Hawking mass covariance.
The full SOL and EXTPOS hypotheses remain explicit. -/
theorem mgAppData_of_inputs (hε : 0 < ε)
    (hu : uEps ε ∈ Ico uIn 0)
    (hP1 : |uIn| < b0K n Λ ^ (-(1/(b0c n^2+1))))
    (Lp Le : ℝ → ℝ)
    (hLp : ∀ v ∈ Ico (uEps ε) 0, 0 < Lp v)
    (hLe : ∀ V ∈ Icc (b0VC n Λ (uEps ε)) V0, 0 < Le V)
    (hLp0 : Lp (uEps ε) = 1)
    (hMatch : Le (b0VC n Λ (uEps ε)) =
      2*(n:ℝ)*|b0VC n Λ (uEps ε)|^(2*(n:ℝ)-1) * Lp (b0vC n Λ (uEps ε)))
    (hRayp :
      let I := Ico (uEps ε) 0
      let f := fun v => r (toUV n (uEps ε,v))
      let p := fun v => φ (toUV n (uEps ε,v))
      ∀ v ∈ I, HasDerivWithinAt (fun y => Real.log (Lp y))
        ((derivWithin (derivWithin f I) I v + f v * ((1-ε)*derivWithin p I v)^2) /
          derivWithin f I v) I v)
    (hRaye :
      let I := Icc (b0VC n Λ (uEps ε)) V0
      let f := fun V => r (uEps ε,V)
      let p := fun V => φ (uEps ε,V)
      ∀ V ∈ I, HasDerivWithinAt (fun y => Real.log (Le y))
        ((derivWithin (derivWithin f I) I V + f V * ((1-ε)*derivWithin p I V)^2) /
          derivWithin f I V) I V) :
    0 < forwardRadius r V0 ε ∧
    ContDiffOn ℝ 3 (forwardDatum n r φ V0 ε) (Icc 0 (forwardRadius r V0 ε)) ∧
    (∀ V ∈ forwardConeInterval n V0 ε,
      let vmodel := 2 * r (uEps ε,V)
      r (uEps ε,V) = vmodel/2 ∧
      (1-ε)*φ (uEps ε,V) = forwardDatum n r φ V0 ε (vmodel/2)) ∧
    (∃! trace : Icc 0 (2*forwardRadius r V0 ε) → ℝ × ℝ × ℝ,
      ∀ v, trace v = ((v : ℝ)/2,forwardDatum n r φ V0 ε ((v : ℝ)/2),
        Elem.dataOmega2 (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) ((v : ℝ)/2))) ∧
    ((∀ v ∈ Ico (uEps ε) 0,
      Lp v = 2 * derivWithin (fun w => r (toUV n (uEps ε,w))) (Ico (uEps ε) 0) v *
        Elem.dataOmega2 (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε)
          (r (toUV n (uEps ε,v)))) ∧
    (∀ V ∈ Icc (b0VC n Λ (uEps ε)) V0,
      Le V = 2 * partialV (b0P n uIn V0) r (uEps ε,V) *
        Elem.dataOmega2 (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (r (uEps ε,V))) ∧
    Lp (uEps ε) = 1 ∧
    Elem.dataOmega2 (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) 0 = 1 ∧
    ContDiffOn ℝ 3 Le (Icc (b0VC n Λ (uEps ε)) V0) ∧
    ContDiffOn ℝ 3 (fun V => Real.sqrt (Le V)) (Icc (b0VC n Λ (uEps ε)) V0) ∧
    (∀ V ∈ Ico (b0VC n Λ (uEps ε)) 0,
      Le V = 2*(n:ℝ)*|V|^(2*(n:ℝ)-1) * Lp (b0vOfV n V))) ∧
    (∀ (k : ℕ) (D : Set (ℝ × ℝ)) (Ω r' φ' : ℝ × ℝ → ℝ),
      IsDevelopment k Λ (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) D Ω r' φ' →
      ∀ v ∈ Icc 0 (2 * forwardRadius r V0 ε),
        r' (0,v) = v/2 ∧ φ' (0,v) = forwardDatum n r φ V0 ε (v/2) ∧
        Ω (0,v) = Elem.dataOmega2 (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (v/2) ∧
        hawkingMass Λ D Ω r' (0,v) =
          Elem.dataMass Λ (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (v/2)) ∧
    (∀ (k : ℕ) (f fi g gi : ℝ → ℝ) (I I' J J' : Set ℝ) (Db D : Set (ℝ × ℝ))
      (Ωb rb φb Ω r φ : ℝ × ℝ → ℝ),
      DoubleNull.IsNullReparam (k+1) f fi g gi I I' J J' Db D →
      (∀ q ∈ Db, r (f q.1,g q.2) = rb q) →
      (∀ q ∈ Db, φ (f q.1,g q.2) = φb q) →
      (∀ q ∈ Db, Ω (f q.1,g q.2) = Ωb q / (derivWithin f I q.1 * derivWithin g J q.2)) →
      IsDoubleNullSolution k Λ Db Ωb rb φb →
      ∀ q ∈ Db, hawkingMass Λ D Ω r (f q.1,g q.2) = hawkingMass Λ Db Ωb rb q) := by
  have hrad := mgAppData_radiusV_of_inputs hn hΛ huIn hV0 hB0Sol hB0Extpos hε hu
  have hd := hrad.2.2.2.2.2.2.2.2
  have hLap := mgAppData_lapseSource_of_inputs hn hΛ huIn hV0 hB0Sol hB0Extpos
    hε hu hP1 Lp Le hLp hLe hLp0 hMatch hRayp hRaye
  refine ⟨hrad.2.2.2.2.1,hd,?_,Mgapp295.mgAppData_uniqueModelTrace _ _,hLap,?_,?_⟩
  · intro V hV
    dsimp only
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact ⟨rfl,(forwardDatum_on_cone hrad.1.injOn hV).symm⟩
  · intro k D Ω r' φ' hdev v hv
    have htrace := Gt06b.gt06_coneRadiusAndScalar hdev (p := (0,v)) ⟨rfl,hv⟩
    have hmass := LocPos.mgDataMass hΛ hd hdev hv
    exact ⟨htrace.1,htrace.2,hmass.1,hmass.2.2⟩
  · intro k f fi g gi I I' J J' Db D Ωb rb φb Ω r' φ' hmap hr hφ hΩ hsol q hq
    exact (DoubleNull.hawkingMass_sign_reparam hmap hr hφ hΩ hsol hq).1

end
end CriticalCollapse.MgEndA
