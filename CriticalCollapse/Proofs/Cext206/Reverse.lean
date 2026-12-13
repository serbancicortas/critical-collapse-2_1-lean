module

public import CriticalCollapse.Proofs.Cext206.GaugeMetric
public import CriticalCollapse.Proofs.Cext206.NormalizedScalar
public import CriticalCollapse.Proofs.CextO2.Closedness

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO CextO2 CtxGs187 Ctx202 Loc4 Loc4b DoubleNull ZClass ReadyD179 Znorm186
open scoped ENNReal

/-- Graph node CTX-GC(d), reverse implication:
finite normalized Z₂ gives finite model top₂ when the actual C³ gauge's
third jet is β-Hölder. This is precisely the qualitative source condition;
all field laws, domains, classical orders and slope bounds are produced
from the development. -/
theorem ctxGc_modelTopTwo_finite_of_normalized {Λ R c ℓ α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hℓ : 0 < ℓ)
    (hsub : centreTriangle c (c+ℓ) ⊆ D) (hα : 1/2 < α ∧ α < 1)
    (hG3 : holderSemi1 (α-1/2) (Icc c (c+ℓ))
      (iteratedDerivWithin 3 (coneGauge r c ℓ) (Icc c (c+ℓ))) < ⊤)
    (hZ : zTwo α (rhoTDomain (cnNullDomain r c ℓ)) (cnTriple Ω r φ c ℓ) < ⊤) :
    topTwo α (rhoTDomain (centreTriangle c (c+ℓ)))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤ := by
  let Q := centreTriangle c (c+ℓ)
  let I := Icc c (c+ℓ)
  let f := coneGauge r c ℓ
  let fi := Function.invFunOn f I
  let Db := cnNullDomain r c ℓ
  let Ωb := cnLapseSquared Ω r c ℓ
  let rb := cnField r c ℓ r
  let φb := cnField r c ℓ φ
  have hcb : c < c+ℓ := by linarith
  have hu := uniqueDiffOn_centreTriangle hcb
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hsub hu
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hsub hu
  obtain ⟨hg,_,_,_,_,_,hnew,_,_⟩ := C3Gauge.loc4Gauge_transport hcb hsQ hcQ
  change IsIncrDiffeoOn 3 f fi I (f '' I) at hg
  change IsDoubleNullSolution 2 Λ Db Ωb rb φb at hnew
  have hbox : Q ⊆ I ×ˢ I := fun p hp =>
    ⟨⟨hp.1,hp.2.1.trans hp.2.2⟩,⟨hp.1.trans hp.2.1,hp.2.2⟩⟩
  have hrLaw : ∀ q ∈ Q, rb (f q.1,f q.2) = r q := by
    intro q hq
    exact ctxGc_field_chain hg.strictMonoOn.injOn hq
  have hφLaw : ∀ q ∈ Q, φb (f q.1,f q.2) = φ q := by
    intro q hq
    exact ctxGc_field_chain hg.strictMonoOn.injOn hq
  have hΩLaw : ∀ q ∈ Q, Ωb (f q.1,f q.2) =
      Ω q/(derivWithin f I q.1*derivWithin f I q.2) := by
    intro q hq
    change Ω (fi (f q.1),fi (f q.2))/
      (derivWithin f I (fi (f q.1))*derivWithin f I (fi (f q.2))) = _
    rw [hg.leftInvOn (hbox hq).1,hg.leftInvOn (hbox hq).2]
  change zTop 3 α (rhoTDomain Db) (pullbackRhoT rb)+
    zTop 2 α (rhoTDomain Db) (pullbackRhoT (fun p => Real.log (Ωb p)))+
    zTop 2 α (rhoTDomain Db) (pullbackRhoT φb) < ⊤ at hZ
  obtain ⟨hzw,hzφ⟩ := ENNReal.add_lt_top.mp hZ
  obtain ⟨hzr,hzω⟩ := ENNReal.add_lt_top.mp hzw
  have hφsize : c3xWeightedDerivativeSize 2 α (rhoTDomain Db) (pullbackRhoT φb) < ⊤ := by
    rwa [weightedSize_eq_zTop]
  have holder_le (n : ℕ) (g : ℝ × ℝ → ℝ) :
      c3xHolderDerivativeSize n (α-1/2) (rhoTDomain Db) g ≤
        c3xWeightedDerivativeSize n α (rhoTDomain Db) g :=
    iSup_mono fun _ => le_self_add
  have hrsize := (holder_le 3 (pullbackRhoT rb)).trans_lt
    (show c3xWeightedDerivativeSize 3 α (rhoTDomain Db) (pullbackRhoT rb) < ⊤ by
      rwa [weightedSize_eq_zTop])
  have hωsize := (holder_le 2 (pullbackRhoT (fun p => Real.log (Ωb p)))).trans_lt
    (show c3xWeightedDerivativeSize 2 α (rhoTDomain Db) (pullbackRhoT (fun p => Real.log (Ωb p))) < ⊤ by
      rwa [weightedSize_eq_zTop])
  obtain ⟨C,hC,hslopes⟩ := Gauge3.ctxGc_compact_slopes hg
  have hscalar := Gauge3.ctxGc_scalarTwo_of_convex hα.1.le hα.2.le hg hslopes
    (convex_centreTriangle c (c+ℓ)) (LocPos.isCompact_centreTriangle c (c+ℓ)) hu
    (fun p hp => hp.2.1) hnew.2.1 hbox rfl hφLaw hnew.2.2.2.2.1 hφsize
  have hmetric := Gauge3.ctxGc_geometryTwo_of_convex (by linarith [hα.1])
    (by linarith [hα.2]) hg hslopes (convex_centreTriangle c (c+ℓ))
    (LocPos.isCompact_centreTriangle c (c+ℓ)) hu (fun p hp => hp.2.1)
    hnew.2.1 hbox rfl hrLaw hΩLaw hG3 hnew.2.2.2.1 hnew.2.2.1
    hnew.2.2.2.2.2.1 hrsize hωsize
  have hω := hsQ.2.2.1.log (fun p hp => (hsQ.2.2.2.2.2.1 p hp).ne')
  apply topTwo_finite_of_components (uniqueDiffOn_rhoTDomain hu)
    (GC3.rhoTDomain_compact (LocPos.isCompact_centreTriangle c (c+ℓ)))
    (contDiffOn_pullbackRhoT hω) (contDiffOn_pullbackRhoT hsQ.2.2.2.1)
    (contDiffOn_pullbackRhoT hsQ.2.2.2.2.1)
  · intro i
    obtain ⟨w,hw⟩ := secondPartial_is_word (rhoTDomain Q) (pullbackRhoT φ) i
    rw [hw]
    exact (le_iSup (fun d : Fin 2 → Bool => zSemi α (rhoTDomain Q)
      ((List.ofFn d).foldr (fun b g => pd (rhoTDomain Q) b g) (pullbackRhoT φ))) w).trans_lt hscalar
  · intro i
    obtain ⟨w,hw⟩ := secondPartial_is_word (rhoTDomain Q) (pullbackRhoT (fun p => Real.log (Ω p))) i
    rw [hw]
    exact (le_iSup (fun d : Fin 2 → Bool => holderSemi (α-1/2) (rhoTDomain Q)
      ((List.ofFn d).foldr (fun b g => pd (rhoTDomain Q) b g)
        (pullbackRhoT (fun p => Real.log (Ω p))))) w).trans_lt hmetric.2
  · intro i
    obtain ⟨w,hw⟩ := thirdPartial_is_word (rhoTDomain Q) (pullbackRhoT r) i
    rw [hw]
    exact (le_iSup (fun d : Fin 3 → Bool => holderSemi (α-1/2) (rhoTDomain Q)
      ((List.ofFn d).foldr (fun b g => pd (rhoTDomain Q) b g) (pullbackRhoT r))) w).trans_lt hmetric.1

end CriticalCollapse.Cext206
