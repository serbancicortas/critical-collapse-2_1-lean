module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.SharpScalarTransport
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.ClosedBootstrap
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.SharpRadius

@[expose] public section
namespace CriticalCollapse.Cond
open Set B0 B0x287 Elem NCData O2Chain
set_option autoImplicit false

/-- Proposition 6.4, lines 2609–2614. The sharp scalar and radius rows on one
prescribed development, including the logarithmic weight in the outgoing
chart. The same solution has the incoming matching scalar anchor. -/
theorem firstStrip_prescribedSharpDifferences {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2-α)/40 ∧ ∀ η ∈ Ioc (0 : ℝ) η₀,
    let θ := η/(40*(n:ℝ))
    ∃ B > 0, ∃ C₀ > 0, ∃ U > 0, ∃ E > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo (0 : ℝ) (min E (eps1 uIn)),
      let d := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let I := regionIEps uIn (uEps ε) c Λ ε
      let D := I ∪ S
      let T := EpsChainB.firstStripV n c Λ uIn ε
      ∀ Ωe re φe : ℝ × ℝ → ℝ, uIn < uEps ε → D ⊆ b0D uIn →
      IsDoubleNullSolution 3 Λ D Ωe re φe → HasCenterData D (phiCenterLog d) Ωe re φe →
      HasCenterData I (phiCenterLog d) Ωe re φe →
      (∀ v, (uEps ε,v) ∈ I → re (uEps ε,v) = rb (toUV n (uEps ε,v)) ∧
        φe (uEps ε,v) = (1-ε)*φb (toUV n (uEps ε,v))) →
      (∀ p ∈ S, 0 < partialV D re p) →
      let inv := fun z : ℝ × ℝ => (z.1,b0vOfV n z.2)
      let R := re ∘ inv
      let Φ := φe ∘ inv
      let scaled := fun z => (1-ε)*φb z
      (∀ z ∈ T,
        let x := |z.1|
        |R z - rb z| ≤ B * θ⁻¹ * ε * x^(c^2 + 2 - θ) ∧
        |differenceU T R rb z| ≤ B * θ⁻¹ * ε * x^(2 - θ) ∧
        |differenceV T n ε (partialU T R) (partialU T rb) z| ≤ B * θ⁻¹ * ε * x^(c^2 + 1 - θ) ∧
        |differenceU T Φ scaled z| ≤ B * θ⁻¹^2 * ε * x^((c^2 - 1) / 2 - 2 * θ) ∧
        |differenceV T n ε Φ scaled z| ≤ B * θ⁻¹^2 * ε *
          (x^(c^2 + 1 - 2 * θ) + (1+Real.log (1/|z.2|))*|z.2|^((n : ℝ)-1)*x^(-(1/2):ℝ))) ∧
      (let v := vCurveEps c Λ ε uIn
       |φe (uIn,v) - (1-ε)*φb (toUV n (uIn,v))| ≤
         C₀*ε*rb (toUV n (uIn,v))*|uIn|^(1+α/(2*c^2)-α-2*θ)) := by
  intro c α
  obtain ⟨ηw,hw,hlim,weak⟩ := firstStrip_prescribedClosedBootstrap n hn Λ hΛ
  obtain ⟨ηr,hr,_,sharp⟩ := firstStrip_prescribedSharpRadius n hn Λ hΛ
  obtain ⟨ηs,hs,_,scalar⟩ := ScalarTransport.firstStrip_scalarTransport n hn Λ hΛ
  let η₀ := min ηw (min ηr (min ηs 1))
  refine ⟨η₀,lt_min hw (lt_min hr (lt_min hs one_pos)),(min_le_left _ _).trans hlim,?_⟩
  intro η hη θ
  have par {k : ℝ} (h : η₀ ≤ k) : η ∈ Ioc 0 k := ⟨hη.1,hη.2.trans h⟩
  obtain ⟨C,hC,Cb,hCb,_,_,Uw,hUw,Ew,hEw,_,W⟩ := weak η (par (min_le_left _ _))
  obtain ⟨Cr,hCr,Ur,hUr,Er,hEr,_,R⟩ := sharp η (par (by simp [η₀,min_le_iff])) C hC
  obtain ⟨Bg,hBg,Ug,hUg,Eg,hEg,G⟩ := firstStrip_c1BackgroundCoefficients hn hΛ
  obtain ⟨Bm,hBm,Um,hUm,Em,hEm,M⟩ := firstStrip_c1MatchingAndAnchor hn hΛ (par (by simp [η₀,min_le_iff]))
  let K := max Bg Bm
  obtain ⟨Cφ,hCφ,Us,hUs,Es,hEs,_,H⟩ := scalar η (par (by simp [η₀,min_le_iff]))
    K (hBg.trans_le (le_max_left _ _)) C hC Cb hCb Cr hCr
  let U := min Uw (min Ur (min Ug (min Um Us)))
  let E := min Ew (min Er (min Eg (min Em Es)))
  let B := max Cr Cφ
  refine ⟨B,hCr.trans_le (le_max_left _ _),Bm,hBm,
    U,lt_min hUw (lt_min hUr (lt_min hUg (lt_min hUm hUs))),
    E,lt_min hEw (lt_min hEr (lt_min hEg (lt_min hEm hEs))),?_⟩
  intro a ha V₀ hV Ωb rb φb sol center ε he d S I D T Ωe re φe ht hDB se ce ci tr pos inv R' Φ scaled
  have cone {Z : ℝ} (h : U ≤ Z) : a ∈ Ico (-Z) 0 := ⟨(neg_le_neg h).trans ha.1,ha.2⟩
  have cut {Z : ℝ} (h : E ≤ Z) : ε ∈ Ioo 0 (min Z (eps1 a)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ h)⟩
  have wk := W a (cone (min_le_left _ _)) V₀ hV Ωb rb φb sol center ε (cut (min_le_left _ _))
    Ωe re φe ht hDB se ce ci tr pos
  have logs := fun p (hp : p ∈ S) => (wk p hp).2.2
  have rad := R a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb sol center ε
    (cut (by simp [E,min_le_iff])) D Ωe re φe subset_union_right subset_union_left se ce tr pos logs
  have curve := M a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb sol center ε
    (cut (by simp [E,min_le_iff])) D Ωe re φe subset_union_left se ce tr
  have bg := G a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb sol center ε
    ⟨he.1,(cut (Z := Eg) (by simp [E,min_le_iff])).2.trans_le (min_le_left _ _)⟩
  have H' := H a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb sol center ε
    (cut (by simp [E,min_le_iff])) D Ωe re φe subset_union_right (LocRi191.gtContU_solution_two se)
  have epspos := he.1
  have hnPos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have θpos : 0 < θ := div_pos hη.1 (mul_pos (by norm_num) hnPos)
  have up {x b k w : ℝ} (hb : 0 < b) (hk : b ≤ k) (h : |x| ≤ b*w) : |x| ≤ k*w :=
    h.trans (mul_le_mul_of_nonneg_right hk (nonneg_of_mul_nonneg_right ((abs_nonneg x).trans h) hb))
  have base : Bg ≤ K := le_max_left _ _
  have boundary : Bm ≤ K := le_max_right _ _
  have allScalar := H' (by
    intro p hp
    obtain ⟨_,pv,lo,hi,du,_,dv,prod,γ,φu,φv⟩ := bg p hp
    refine ⟨pv,pos p hp,lo,hi,du,prod.trans ?_,dv.trans ?_,γ.trans ?_,up hBg base φu,up hBg base φv⟩
    all_goals gcongr)
    logs (by
      intro u hu
      obtain ⟨_,_,b₁,b₂,b₃⟩ := curve.1 u hu
      refine ⟨b₁.trans ?_,b₂.trans ?_,b₃.trans ?_⟩
      all_goals gcongr)
    (fun z hz => ⟨(rad z hz).1,(rad z hz).2.1⟩)
    (by rintro _ ⟨p,hp,rfl⟩; exact (wk p hp).1)
  refine ⟨?_,curve.2⟩
  intro z hz
  obtain ⟨r₁,r₂,r₃,_⟩ := rad z hz
  obtain ⟨s₁,s₂,_⟩ := allScalar z hz
  have rle : Cr ≤ B := le_max_left _ _
  have sle : Cφ ≤ B := le_max_right _ _
  refine ⟨r₁.trans ?_,r₂.trans ?_,r₃.trans ?_,s₁.trans ?_,?_⟩
  · gcongr
  · gcongr
  · gcongr
  · gcongr
  · simp only [mul_assoc] at s₂ ⊢
    exact up hCφ sle s₂

end CriticalCollapse.Cond
