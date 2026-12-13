module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.ComparisonBootstrapC1
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.ComparisonChart
public import CriticalCollapse.Proofs.P66ExtA.ComparisonSourceCoordinate

@[expose] public section
namespace CriticalCollapse.Cond

open Set B0 B0x287 DoubleNull Elem Geom NCData P66ExtA Rrx294

/-- The pointwise exterior bootstrap rows at the audited loss. -/
def ExteriorNativePointRows (q α η B ε : ℝ) (Q DB : Set (ℝ × ℝ))
    (Ω r φ Ωb rb φb : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  let x := |p.1|
  |partialV Q φ p - (1-ε)*partialV DB φb p| ≤ B*ε*x^(q+1-η) ∧
  |partialU Q φ p - (1-ε)*partialU DB φb p| ≤ B*ε*x^(1-α-η) ∧
  |Real.log (Ω p)-Real.log (Ωb p)| ≤ B*ε*x^(-η) ∧
  |partialV Q r p - partialV DB rb p| ≤ B*ε*x^(q+2-η)

/-- The four first-order comparisons, expressed on the full derivative carriers. -/
def ExteriorNativeFirstRows (q α η C ε : ℝ) (Q DB : Set (ℝ × ℝ))
    (r φ rb φb : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  let x := |p.1|
  |r p-rb p| ≤ C*ε*x^(q+2-η) ∧
  |partialU Q r p-partialU DB rb p| ≤ C*ε*(x^(2-η)+p.2*x^(q+1-η)) ∧
  |partialU Q φ p-(1-ε)*partialU DB φb p| ≤ C*ε*x^(1-α-η) ∧
  |partialV Q φ p-(1-ε)*partialV DB φb p| ≤ C*ε*x^(q+1-η)

/-- Apply the exterior difference interfaces at the audited coefficient,
allowing the absolute size estimates to have their own larger coefficient. -/
theorem exteriorNative_compare
    (hBoot : Skel.P_exterior_region_epsilon_proposition_difference_bootstrap_ext)
    (hC1 : Skel.P_exterior_region_epsilon_proposition_c1_differences_exterior)
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (η CE CS B Cω Cη : ℝ) (hη : η ∈ Ioc (0:ℝ) ((2-b0alpha n)/4))
    (hCE : 1 ≤ CE) (hCS : 1 ≤ CS) (hB : 0 < B) (hω : 0 < Cω) (hηC : 0 < Cη) :
    let c := b0c n
    let q := c^2
    let α := b0alpha n
    let κ := kappaLN n c Λ
    let Jc := 128*(max CE (max (4/κ) 1))^2
    let κ₁ := min 1 (κ/(2*CE))*(4:ℝ)^(-(q+2))
    ∃ U CB CC : ℝ, U ∈ Ioc (0:ℝ) 1 ∧ 0 < CB ∧ 0 < CC ∧
    ∀ {a V₀ : ℝ}, a ∈ Ico (-U) 0 → V₀ ∈ Ioc 0 (min 1 Jc⁻¹) →
    ∀ {Ωb rb φb : ℝ × ℝ → ℝ},
    let DB := b0P n a V₀
    let E := regionExt a V₀
    IsDoubleNullSolution 3 Λ DB Ωb rb φb →
    HasCenterData (b0D a) (phiCenterLog c) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    (∀ p ∈ E, exteriorComparisonSizeRows q CS E Ωb rb φb p) →
    ∀ {ε : ℝ}, ε ∈ Ioo 0 1 →
    let t := uEps ε
    let S := epsilonVSeam n c Λ ε
    let F := tildeV ε q |t| (fun v => Ωb (t,v)/partialV DB rb (t,v))
    a < t → S ∈ Ioo (b0VGamma n t) 0 → |t|^η ≤ ε →
    (∀ p ∈ DB, 0 < partialV DB rb p) →
    (∀ v ∈ Icc 0 V₀, let L := fun z => Real.log (Ωb z)
      |t|^q/CE ≤ Ωb (t,v) ∧ Ωb (t,v) ≤ CE*|t|^q ∧
      κ/4*|t|^(q+2) ≤ partialV DB rb (t,v) ∧ partialV DB rb (t,v) ≤ CE*|t|^(q+2) ∧
      |((partialV DB)^[2] rb) (t,v)| ≤ CE*|t|^(2*(q+1)+1) ∧
      |((partialV DB)^[3] rb) (t,v)| ≤ CE*|t|^(3*(q+1)+1) ∧
      |partialV DB L (t,v)| ≤ CE*|t|^(q+1) ∧
      |((partialV DB)^[2] L) (t,v)| ≤ CE*|t|^(2*(q+1))) →
    ∀ {T : ℝ → ℝ}, EqOn T F (Icc 0 V₀) →
    let W := T V₀
    let Q := exteriorRectangle a t W
    ∀ {Ω r φ : ℝ × ℝ → ℝ},
    IsDoubleNullSolution 3 Λ Q Ω r φ →
    (∀ p ∈ Q, exteriorComparisonSizeRows q CS Q Ω r φ p) →
    (∀ v ∈ Icc 0 V₀, r (t,T v) = rb (t,v) ∧ φ (t,T v) = (1-ε)*φb (t,v) ∧
      Ω (t,T v) = |t|^(-ε*q*(2-ε))*Ωb (t,v)) →
    (∀ u ∈ Icc a t,
      |Gt36.bondiGammabar Q r (u,0)-Gt36.bondiGammabar DB rb (u,0)| ≤ B*ε*|u|^(2-η) ∧
      |partialU Q φ (u,0)-(1-ε)*partialU DB φb (u,0)| ≤ B*ε*|u|^(1-α-η)) →
    (∀ u ∈ Icc a t, let bound := Cω*ε*(1+Real.log (1/|u|))
      |Real.log (Ω (u,0))-Real.log (Ωb (u,0))| ≤ bound ∧ bound ≤ Cη*ε*|u|^(-η)) →
    let Y := min (κ₁*V₀/2) V₀
    let QY := exteriorRectangle a t Y
    2*Y ≤ W ∧
    (∀ p ∈ QY, ExteriorNativePointRows q α η CB ε Q DB Ω r φ Ωb rb φb p) ∧
    ∀ loss : ℝ, loss = η ∨ loss = 2*η →
      ∀ p ∈ QY, ExteriorNativeFirstRows q α loss CC ε Q DB r φ rb φb p := by
  intro c q α κ Jc κ₁
  obtain ⟨U,CB,CC,hU,hCB,hCC,run⟩ :=
    exteriorComparison_bootstrapC1_from_edge hBoot hC1 n hn Λ hΛ η CE CS B Cω Cη 1
      hη hCE hCS hB hω hηC one_pos
  refine ⟨U,CB,CC,hU,hCB,hCC,?_⟩
  intro a V₀ ha hV Ωb rb φb DB E hDB hCenter hSize ε hε t S F hat hs hDecay hPos hData
    T hTF W Q Ω r φ hSol hSizeQ hTerm hEdge hLog Y QY
  have ht := uEps_neg hε.1
  have hκ : 0 < κ := by
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛ' := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]; positivity
  have htI : t ∈ Ico a 0 := ⟨hat.le,ht⟩
  let χ := tildeV ε q |t| (fun v => Ωb (t,v)/derivWithin (fun z => rb (t,z)) (Icc S V₀) v)
  obtain ⟨_,hY,hYW,hW1,hZero,hMaps,hRight,hJac⟩ :=
    exteriorComparison_chartBounds (c := c) hV.1 hs.2 hε
      (b0Par_c_sq_mem n hn).1.2.le hCE hκ htI hs.1.le (hV.2.trans (min_le_right _ _))
      hDB (fun _ hv => hPos _ ⟨hat.le,ht,hs.1.le.trans hv.1,hv.2⟩) hData
  have eχ : EqOn χ F (Icc S V₀) :=
    (exteriorComparisonCoordinate_eq_native hn hV.1 htI hs.1.le hDB.2.2.2.1).1
  have eT : EqOn χ T (Icc 0 V₀) := fun v hv => (eχ ⟨hs.2.le.trans hv.1,hv.2⟩).trans (hTF hv).symm
  have eW : χ V₀ = W := eT ⟨hV.1.le,le_rfl⟩
  have hχQ : kR a t 0 (χ V₀) ⊆ Q := by rw [eW]; exact Subset.rfl
  have hEShape : E = Ico a (0:ℝ) ×ˢ Icc 0 V₀ := by
    ext p; exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  have hESub : E ⊆ DB := fun _ hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hEDiff : UniqueDiffOn ℝ E := CovRootA.uniqueDiffOn_regionExt hV.1
  have first := run a ha V₀ hV Ωb rb φb hDB hCenter
  rw [← hEShape] at first
  obtain ⟨points,rows⟩ := first (Model2.isDoubleNullSolution_mono hDB hESub hEDiff) hSize ε hε
    hat (by simpa only [one_mul] using hDecay) hY hYW hW1 hZero hMaps (fun w hw => (hJac w hw).1)
    Q Ω r φ hχQ hSol (fun p hp => hSizeQ p (hχQ hp))
    (fun v hv => by
      change r (t,χ v) = rb (t,v) ∧ φ (t,χ v) = (1-ε)*φb (t,v) ∧
        Ω (t,χ v) = |t|^(-(ε*q*(2-ε)))*Ωb (t,v)
      rw [eT hv]
      simpa only [neg_mul] using hTerm v hv) hRight hEdge hLog
  have hQYE : QY ⊆ E := fun _ hp => ⟨hp.1.1,hp.1.2.trans_lt ht,hp.2.1,hp.2.2.trans hY.2.le⟩
  have bU {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f DB) {p : ℝ × ℝ} (hp : p ∈ E) :=
    Model2.partialU_subset hESub hEDiff hp (hf p (hESub hp))
  have bV {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f DB) {p : ℝ × ℝ} (hp : p ∈ E) :=
    Model2.partialV_subset hESub hEDiff hp (hf p (hESub hp))
  have rbD := hDB.2.2.2.1.differentiableOn (by decide)
  have fbD := hDB.2.2.2.2.1.differentiableOn (by decide)
  have hYW' : 2*Y ≤ χ V₀ := hYW
  refine ⟨eW ▸ hYW',?_,?_⟩
  · intro p hp
    have he := hQYE hp
    unfold ExteriorNativePointRows
    rw [← bV fbD he,← bU fbD he,← bV rbD he]
    exact points p hp
  · intro loss hloss p hp
    have he := hQYE hp
    unfold ExteriorNativeFirstRows
    rw [← bU rbD he,← bU fbD he,← bV fbD he]
    exact rows loss hloss p hp

theorem ExteriorNativeFirstRows.mono {q α η B C ε : ℝ} {Q DB : Set (ℝ × ℝ)}
    {r φ rb φb : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hε : 0 ≤ ε) (hv : 0 ≤ p.2)
    (hBC : B ≤ C) (h : ExteriorNativeFirstRows q α η B ε Q DB r φ rb φb p) :
    ExteriorNativeFirstRows q α η C ε Q DB r φ rb φb p := by
  have up {z x : ℝ} (hz : z ≤ B*ε*x) (hx : 0 ≤ x) :=
    hz.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hε) hx)
  obtain ⟨a,b,c,d⟩ := h
  exact ⟨up a (by positivity),up b (by positivity),up c (by positivity),up d (by positivity)⟩

end CriticalCollapse.Cond
