module

public import CriticalCollapse.Proofs.BnChainA.PrescribedIntegralStrip
public import CriticalCollapse.Proofs.BnChainA.ExteriorSizeFromStrip
public import CriticalCollapse.Proofs.BnChainA.PrescribedConeClosure
public import CriticalCollapse.Proofs.BnChainA.PrescribedIntegralOutgoing
public import CriticalCollapse.Proofs.BnChainA.PrescribedIntegralSeam
public import CriticalCollapse.Proofs.BnChainA.PrescribedIntegralAttachment

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set B0 B0x287 BnChainA C3xCont212 DoubleNull Elem Eps290 GammaCe Gcc258 Geom LocRi191 NCData
  RrChainC P51x289 RrChainD Rrx294
open scoped ContDiff

/-- The P66 size application on the attained second strip, retaining
the two-sided lapse, radius size, and the first outgoing scalar and
log-lapse rows. The prescription and attachment follow the existing
integral-strip construction. -/
private theorem prescribed_strip_exterior_with_first_rows {n : ℕ} {Λ eta : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (A : ℝ) (hA : 0 < A) (C_H : ℝ) (hCH : 1 ≤ C_H) :
    ∃ U > 0, ∃ Vstar > 0, ∃ Cext > 0, ∃ CP > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc (0 : ℝ) Vstar, ∀ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω₀ r₀ φ₀ ∧
        (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω₀) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => r₀ (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φ₀ (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0, r₀ (u,b0VGamma n u)=0 ∧
          hawkingMass Λ (b0P n uIn V₀) Ω₀ r₀ (u,b0VGamma n u)=0 ∧
          φ₀ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
          partialV (b0P n uIn V₀) r₀ (u,b0VGamma n u)/
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2) →
    (∀ p ∈ regionExt uIn V₀,
      kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V₀) r₀ p ∧
      0 < kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2)) →
    let c := b0c n
    HasCurveCData c Λ uIn (regionI c Λ uIn) A (paperLapse n Ω₀) (r₀ ∘ toUV n) (φ₀ ∘ toUV n) →
    ∀ (B : ExteriorBackground 3 n Λ (kappaLN n (b0c n) Λ) C_H uIn)
      (F₀ : ExteriorAuxiliaryFamily B V₀),
    localCkLimit 3 uIn V₀ F₀.lapse Ω₀ →
    localCkLimit 4 uIn V₀ F₀.radius r₀ →
    localCkLimit 3 uIn V₀ F₀.scalar φ₀ →
    ∃ δ > 0,
    let vneg := fun ε => b0Vchart n (vCurveEps (b0c n) Λ ε (uEps ε))
    let oldS := fun ε => Icc (vneg ε) V₀
    let γ := fun ε v => Ω₀ (Elem.uEps ε,v)/derivWithin (fun v => r₀ (Elem.uEps ε,v)) (oldS ε) v
    let F := fun ε v => ∫ t in (0 : ℝ)..v, (2*|Elem.uEps ε|^(c^2)/γ ε t)^(ε*(2-ε))
    let lo := fun ε => F ε (vneg ε)
    let W := fun ε => F ε V₀
    let V := fun ε => Function.invFunOn (F ε) (oldS ε)
    let dφ := fun ε w => (1-ε)*φ₀ (Elem.uEps ε,V ε w)
    let dω := fun ε w => -ε*c^2*(2-ε)*Real.log |Elem.uEps ε|+Real.log (Ω₀ (Elem.uEps ε,V ε w))
    let dr := fun ε w => r₀ (Elem.uEps ε,V ε w)
    ∀ eps ∈ Ioo 0 δ,
    let t := uEps eps
    let v := epsilonSeam c Λ eps
    let Vneg := vneg eps
    let L := b0VGamma n t
    let a := phiCenterLog (cEps c eps)
    let hi := W eps
    uIn < t ∧ lo eps < 0 ∧ 0 < hi ∧ hi ≤ 1 ∧
    ∃ Ωs rs φs : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ (strip2 uIn t (lo eps)) Ωs rs φs ∧
    (∃ K J O G : ℝ → ℝ, ∃ XL : ℝ → ℝ × ℝ × ℝ,
    let X := K V₀
    ∃ d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
      (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
    IsMaximalBackwardDevelopment d ∧
    (∀ V, HasDerivAt K (J V) V ∧ 0 < J V) ∧
    EqOn K (GammaCe.inverseOutgoingChart n) (Icc L (b0VC n Λ t)) ∧
    IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc L V₀)) (Icc L V₀) (Icc t X) ∧
    (∃ η > 0, MixedData 3 Λ uIn t X η a XL d.lapse d.radius d.scalar) ∧
    (∀ V ∈ Icc L V₀,
      d.radius (t,K V) = r₀ (t,V) ∧ d.lapse (t,K V)*J V = G V ∧
      d.scalar (t,K V) = (1-eps)*φ₀ (t,V)) ∧
    (∀ V ∈ Ico L 0,
      G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V)) ∧
    ContDiffOn ℝ ∞ O (Ico t 0) ∧ (∀ x ∈ Ico t 0, 0 < O x) ∧ O t = 1 ∧
    (∀ x ∈ Ico t 0, HasDerivWithinAt (fun s => Real.log (O s))
      (interiorLapseCoefficient t eps (fun s => r₀ (t,b0Vchart n s))
        (fun s => φ₀ (t,b0Vchart n s)) x) (Ico t 0) x) ∧
    ∃ D : NonCollapsingInteriorData t eps Λ,
    ∃ E : NonCollapsingExteriorData D v Vneg V₀,
    E.domain = b0P n uIn V₀ ∧ E.OmegaSq = Ω₀ ∧ E.radius = r₀ ∧ E.phi = φ₀ ∧
    let w := tildeV eps (c^2) |t|
      (fun x => E.OmegaSq (t,x)/partialV E.domain E.radius (t,x))
    let fl := Function.invFunOn w (Icc Vneg 0)
    Vneg < 0 ∧ F eps 0 = 0 ∧
    IsIncrDiffeoOn 4 (F eps) (V eps) (oldS eps) (Icc (lo eps) hi) ∧
    IsIncrDiffeoOn 4 w fl (Icc Vneg 0) (Icc (lo eps) 0) ∧
    EqOn w (F eps) (Icc Vneg 0) ∧
    strip2 uIn t Vneg ⊆ (fun p : ℝ × ℝ => (p.1,K p.2)) ⁻¹' d.domain ∧
    Ωs = (fun p : ℝ × ℝ => d.lapse (p.1,K (fl p.2)) *
      derivWithin K (Icc Vneg 0) (fl p.2) * Real.exp (-coneLogJacobian E (c^2) (fl p.2))) ∧
    rs = (fun p : ℝ × ℝ => d.radius (p.1,K (fl p.2))) ∧
    φs = (fun p : ℝ × ℝ => d.scalar (p.1,K (fl p.2)))) ∧
    let XB := fun u => (rs (u,0),Real.log (Ωs (u,0)),φs (u,0))
    let XE := fun z => (dr eps z,dω eps z,dφ eps z)
    let Q := kR uIn t 0 hi
    ∃ m : BackwardDevelopment 2 Λ Q (dataR uIn t 0 hi) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum t XB XE p).2.1)
      (fun p => (rectangleDatum t XB XE p).1)
      (fun p => (rectangleDatum t XB XE p).2.2),
    IsMaximalBackwardDevelopment m ∧ m.domain = Q ∧
    IsDoubleNullSolution 3 Λ Q m.lapse m.radius m.scalar ∧
    ∀ p ∈ Q, 0 < m.radius p ∧
      Cext⁻¹*|p.1|^(c^2+2) ≤ partialV Q m.radius p ∧
      partialV Q m.radius p ≤ Cext*|p.1|^(c^2+2) ∧
      m.radius p ≤ Cext*|p.1| ∧
      Cext⁻¹*|p.1|^(c^2) ≤ m.lapse p ∧ m.lapse p ≤ Cext*|p.1|^(c^2) ∧
      |partialV Q m.scalar p| ≤ CP*|p.1|^(c^2+1) ∧
      |partialV Q (fun z => Real.log (m.lapse z)) p| ≤ CP*|p.1|^(c^2+1) := by
  classical
  obtain ⟨US,hUS,_,eS,heS,_,CG,hCG,CN,_,BW,hBW,hS⟩ :=
    bnasm_prescribed_strip_in_full_integral hn hΛ heta heta1 A hA
  have hq : 0 ≤ b0c n^2 := sq_nonneg _
  obtain ⟨UE,VE,CE,CB,hUE,hVE,hCE,hCB,hE⟩ :=
    P66ExtB.p66App_size_from_incoming_strip_data n hn Λ hΛ C_H hCH
      (CS := CG) (CR := CN) (Bwidth := BW) (δ₁ := 1/4) (δ₂ := 1/2)
      rfl hCG hBW (by norm_num) (by norm_num) (by linarith)
  obtain ⟨CP,hCP,_,_,_,_,hApp⟩ := hE
  let cap := (128 * (max (max CE (4 / kappaLN n (b0c n) Λ)) 1)^2)⁻¹
  have hcap : 0 < cap := by
    exact inv_pos.mpr (mul_pos (by norm_num)
      (pow_pos (zero_lt_one.trans_le (le_max_right _ _)) _))
  let Cext := 2 * max (max CG CB) 4
  have hCext : 0 < Cext := mul_pos (by norm_num) ((by norm_num : (0 : ℝ) < 4).trans_le (le_max_right _ _))
  refine ⟨min US (min UE (1/2)),lt_min hUS (lt_min hUE (by norm_num)),
    min 1 (min VE cap),lt_min one_pos (lt_min hVE hcap),Cext,hCext,CP,hCP,?_⟩
  intro uIn hu V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt c hAdata B F₀ hΩlim hRlim hφlim
  have huAbs : |uIn| ≤ min US (min UE (1/2)) := by
    rw [abs_of_neg hu.2]
    exact neg_le.mp hu.1
  have huS : uIn ∈ Ico (-US) 0 := ⟨(neg_le_neg (min_le_left US _)).trans hu.1,hu.2⟩
  have hSmall : |uIn| < 1 :=
    ((huAbs.trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt (by norm_num)
  have hε₀ : 0 < eps1 uIn := by
    unfold eps1
    exact one_div_pos.mpr (Real.logb_pos (by norm_num)
      ((lt_div_iff₀ (abs_pos.mpr hu.2.ne)).2 (by simpa using hSmall)))
  obtain ⟨ε₁,hε₁,hεle,hExtApp⟩ := hApp uIn V₀ (min eS (eps1 uIn)) hu.2
    ((huAbs.trans (min_le_right _ _)).trans (min_le_left _ _)) hV₀.1
    ((hV₀.2.trans (min_le_right _ _)).trans (min_le_left _ _))
    ((hV₀.2.trans (min_le_right _ _)).trans (min_le_right _ _))
    (lt_min heS hε₀) Ω₀ r₀ φ₀ hBG B F₀ hΩlim hRlim hφlim
  let vneg := fun eps => b0Vchart n (vCurveEps c Λ eps (uEps eps))
  let oldS := fun eps => Icc (vneg eps) V₀
  let γ := fun eps x => Ω₀ (uEps eps,x) / derivWithin (fun y => r₀ (uEps eps,y)) (oldS eps) x
  let F := fun eps x => ∫ z in (0 : ℝ)..x, (2*|uEps eps|^(c^2)/γ eps z)^(eps*(2-eps))
  let lo := fun eps => F eps (vneg eps)
  let hi := fun eps => F eps V₀
  let V := fun eps => Function.invFunOn (F eps) (oldS eps)
  let dφ := fun eps z => (1-eps)*φ₀ (uEps eps,V eps z)
  let dω := fun eps z => -eps*c^2*(2-eps)*Real.log |uEps eps|+Real.log (Ω₀ (uEps eps,V eps z))
  let dr := fun eps z => r₀ (uEps eps,V eps z)
  have hStripRect (t l : ℝ) : strip2 uIn t l = Icc uIn t ×ˢ Icc l 0 := by
    ext p
    simp only [strip2, mem_ofPred_eq, mem_prod, mem_Icc]
    tauto
  have hAttain (eps : Ioo 0 ε₁) : ∃ Ωs rs φs : ℝ × ℝ → ℝ,
    let e := eps.val
    let t := uEps e
    let Qs := Icc uIn t ×ˢ Icc (lo e) 0
    (IsDoubleNullSolution 3 Λ Qs Ωs rs φs ∧
      (∀ z ∈ Icc (lo e) 0, φs (t,z) = dφ e z ∧ Real.log (Ωs (t,z)) = dω e z ∧
        rs (t,z) = dr e z) ∧
      ∀ p ∈ Qs,
        let U := |p.1|
        let w := |p.2|
        let H := U^(c^2+2)+w^(2*(n : ℝ)-1)
        CG⁻¹*H ≤ partialV Qs (rs) p ∧ partialV Qs (rs) p ≤ CG*H ∧
        CG⁻¹*(U^(c^2)/H) ≤ Gt36.bondiGamma Qs (Ωs) (rs) p ∧
        Gt36.bondiGamma Qs (Ωs) (rs) p ≤ CG*(U^(c^2)/H) ∧
        CG⁻¹*U^(c^2) ≤ (Ωs) p ∧ (Ωs) p ≤ CG*U^(c^2) ∧
        |partialV Qs (φs) p| ≤ CG*(U^(c^2+1)+w^((n : ℝ)-1)*U^(-1/2 : ℝ)) ∧
        |partialV Qs (fun p => Real.log ((Ωs) p)) p| ≤
          CG*(U^(c^2+1)+w^((n : ℝ)-1-(n : ℝ)/(c^2+2))) ∧
        |((partialV Qs)^[2] (rs)) p| ≤
          CG*(U^(2*c^2+3)+U^(c^2+2)*w^((n : ℝ)-1-(n : ℝ)/(c^2+2))+w^(2*(n : ℝ)-2)) ∧
        |((partialV Qs)^[2] (φs)) p| ≤ CG*(U^(2*c^2+2)+w^((n : ℝ)-2)*U^(-1/2 : ℝ)) ∧
        |((partialV Qs)^[2] (fun p => Real.log ((Ωs) p))) p| ≤
          CG*(U^(2*c^2+2)+w^((n : ℝ)-2-(n : ℝ)/(c^2+2))) ∧
        |((partialV Qs)^[3] (rs)) p| ≤
          CG*(U^(3*c^2+4)+U^(c^2+2)*w^((n : ℝ)-2-(n : ℝ)/(c^2+2))+w^(2*(n : ℝ)-3)) ∧
        |((partialV Qs)^[3] (φs)) p| ≤
          CG*(U^(3*c^2+3)+w^((n : ℝ)-3)*U^(-1/2 : ℝ)+
            w^((n : ℝ)-2-(n : ℝ)/(c^2+2))*U^(c^2+1)) ∧
        |partialU Qs (φs) p| ≤ CG*U^(-1 : ℝ)) ∧
    (|lo e| ≤ 1 ∧ |lo e|^(2*(n : ℝ)-1+1) ≤ BW*|t|^(c^2+2) ∧
      ∀ u ∈ Icc uIn t, |rs (u,lo e)-|u|/2| ≤ CN*|u|^(c^2+2) ∧
        |partialU Qs rs (u,lo e)+1/2| ≤ CN*|u|^2) ∧
    let v := epsilonSeam c Λ e
    let Vneg := vneg e
    let L := b0VGamma n t
    let a := phiCenterLog (cEps c e)
    let hi := hi e
    (∃ K J O G : ℝ → ℝ, ∃ XL : ℝ → ℝ × ℝ × ℝ,
    let X := K V₀
    ∃ d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
      (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
    IsMaximalBackwardDevelopment d ∧
    (∀ V, HasDerivAt K (J V) V ∧ 0 < J V) ∧
    EqOn K (GammaCe.inverseOutgoingChart n) (Icc L (b0VC n Λ t)) ∧
    IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc L V₀)) (Icc L V₀) (Icc t X) ∧
    (∃ η > 0, MixedData 3 Λ uIn t X η a XL d.lapse d.radius d.scalar) ∧
    (∀ V ∈ Icc L V₀,
      d.radius (t,K V) = r₀ (t,V) ∧ d.lapse (t,K V)*J V = G V ∧
      d.scalar (t,K V) = (1-e)*φ₀ (t,V)) ∧
    (∀ V ∈ Ico L 0,
      G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V)) ∧
    ContDiffOn ℝ ∞ O (Ico t 0) ∧ (∀ x ∈ Ico t 0, 0 < O x) ∧ O t = 1 ∧
    (∀ x ∈ Ico t 0, HasDerivWithinAt (fun s => Real.log (O s))
      (interiorLapseCoefficient t e (fun s => r₀ (t,b0Vchart n s))
        (fun s => φ₀ (t,b0Vchart n s)) x) (Ico t 0) x) ∧
    ∃ D : NonCollapsingInteriorData t e Λ,
    ∃ E : NonCollapsingExteriorData D v Vneg V₀,
    E.domain = b0P n uIn V₀ ∧ E.OmegaSq = Ω₀ ∧ E.radius = r₀ ∧ E.phi = φ₀ ∧
    let w := tildeV e (c^2) |t|
      (fun x => E.OmegaSq (t,x)/partialV E.domain E.radius (t,x))
    let fl := Function.invFunOn w (Icc Vneg 0)
    Vneg < 0 ∧ F e 0 = 0 ∧
    IsIncrDiffeoOn 4 (F e) (V e) (oldS e) (Icc (lo e) hi) ∧
    IsIncrDiffeoOn 4 w fl (Icc Vneg 0) (Icc (lo e) 0) ∧
    EqOn w (F e) (Icc Vneg 0) ∧
    strip2 uIn t Vneg ⊆ (fun p : ℝ × ℝ => (p.1,K p.2)) ⁻¹' d.domain ∧
    Ωs = (fun p : ℝ × ℝ => d.lapse (p.1,K (fl p.2)) *
      derivWithin K (Icc Vneg 0) (fl p.2) * Real.exp (-coneLogJacobian E (c^2) (fl p.2))) ∧
    rs = (fun p : ℝ × ℝ => d.radius (p.1,K (fl p.2))) ∧
    φs = (fun p : ℝ × ℝ => d.scalar (p.1,K (fl p.2)))) := by
    have he' : (eps : ℝ) < min eS (eps1 uIn) := eps.property.2.trans_le hεle
    obtain ⟨K,J,O,G,XL,d,hMax,hJ,hK,hChart,hData,hTrace,hNeg,hO,hOpos,hO0,hORay,
      D,E,hEDom,hEO,hER,hEF,hV,hLo,hZero,hHi,hFull,hLeft,hEq,hInv,hCover,hSol,hTop,
      hRows,hUnit,hWidth,hIncoming⟩ :=
      hS uIn huS V₀ ⟨hV₀.1,hV₀.2.trans (min_le_left _ _)⟩ Ω₀ r₀ φ₀ hBG hExt
        hAdata eps.val eps.property.1 (he'.le.trans (min_le_left _ _))
        (he'.trans_le (min_le_right _ _))
    simp only [hStripRect] at hSol hRows hIncoming
    exact ⟨_,_,_,⟨hSol,hTop,hRows⟩,⟨hUnit,hWidth,hIncoming⟩,
      K,J,O,G,XL,d,hMax,hJ,hK,hChart,hData,hTrace,hNeg,hO,hOpos,hO0,hORay,
      D,E,hEDom,hEO,hER,hEF,hV,hZero,hFull,hLeft,hEq,hCover,rfl,rfl,rfl⟩
  choose Ωatt ratt φatt hatt using hAttain
  let Ωs := fun eps => if he : eps ∈ Ioo 0 ε₁ then Ωatt ⟨eps,he⟩ else fun _ => 0
  let rs := fun eps => if he : eps ∈ Ioo 0 ε₁ then ratt ⟨eps,he⟩ else fun _ => 0
  let φs := fun eps => if he : eps ∈ Ioo 0 ε₁ then φatt ⟨eps,he⟩ else fun _ => 0
  obtain ⟨δ,hδ,hOut⟩ := hExtApp Ωs rs φs
    (fun eps he _ => by simpa only [Ωs,rs,φs,dite_eq_left he] using (hatt ⟨eps,he⟩).1)
    (fun eps he _ => by simpa only [rs,dite_eq_left he] using (hatt ⟨eps,he⟩).2.1)
  refine ⟨δ,hδ,?_⟩
  intro vneg' oldS' γ' F' lo' W' V' dφ' dω' dr' eps he
  obtain ⟨ht,he₁,hLo,hHi,hHi1,m,hMax,hDom,hSol,hRows,_⟩ := hOut eps he
  have he' : eps ∈ Ioo 0 ε₁ := ⟨he.1,he₁⟩
  refine ⟨ht,hLo,hHi,hHi1,Ωs eps,rs eps,φs eps,?_,?_,m,hMax,hDom,hSol,?_⟩
  · simpa only [hStripRect,Ωs,rs,φs,dite_eq_left he'] using (hatt ⟨eps,he'⟩).1.1
  · simpa only [Ωs,rs,φs,dite_eq_left he'] using (hatt ⟨eps,he'⟩).2.2
  · intro p hp
    obtain ⟨hLower,hUpper,hR,hRUpper,_,_,_,_,hLapseLower,hLapse,hLog,hScalar,_⟩ := hRows p hp
    have hp0 : p.1 < 0 := hp.1.2.trans_lt (uEps_neg he.1)
    have hOne : (1 : ℕ) ∈ Icc (1 : ℕ) 2 := ⟨le_rfl,by decide⟩
    have hS := hScalar 1 hOne
    have hL := hLog 1 hOne
    simp only [Function.iterate_one,Nat.cast_one,one_mul] at hS hL
    exact ⟨(mul_pos (inv_pos.mpr hCext) (abs_pos.mpr hp0.ne)).trans_le hR,
      hLower,hUpper,hRUpper,hLapseLower,hLapse,hS,hL⟩


/-- Graph node BNCD-Z, exterior H6 rows (BNCD-CLOSE §3.3).
The first-order P66 bounds in the natural integral chart hold on the
exterior of the same attained mixed development. Both characteristic
traces match in that chart. In particular the outgoing log-lapse row
comes from the complete P66 size application, with its own constant
fixed before the choice of cone and epsilon. -/
theorem bncdZ_prescribed_native_exterior_rows {n : ℕ} {Λ eta : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (A : ℝ) (hA : 0 < A) (C_H : ℝ) (hCH : 1 ≤ C_H) :
    ∃ U > 0, ∃ Vstar > 0, ∃ Cext > 0, ∃ CP > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc (0 : ℝ) Vstar, ∀ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω₀ r₀ φ₀ ∧
        (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω₀) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => r₀ (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φ₀ (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0, r₀ (u,b0VGamma n u)=0 ∧
          hawkingMass Λ (b0P n uIn V₀) Ω₀ r₀ (u,b0VGamma n u)=0 ∧
          φ₀ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
          partialV (b0P n uIn V₀) r₀ (u,b0VGamma n u)/
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2) →
    (∀ p ∈ regionExt uIn V₀,
      kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V₀) r₀ p ∧
      0 < kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2)) →
    let c := b0c n
    HasCurveCData c Λ uIn (regionI c Λ uIn) A (paperLapse n Ω₀) (r₀ ∘ toUV n) (φ₀ ∘ toUV n) →
    ∀ (B : ExteriorBackground 3 n Λ (kappaLN n (b0c n) Λ) C_H uIn)
      (F₀ : ExteriorAuxiliaryFamily B V₀),
    localCkLimit 3 uIn V₀ F₀.lapse Ω₀ →
    localCkLimit 4 uIn V₀ F₀.radius r₀ →
    localCkLimit 3 uIn V₀ F₀.scalar φ₀ →
    ∃ δ > 0,
    let vneg := fun ε => b0Vchart n (vCurveEps (b0c n) Λ ε (uEps ε))
    let oldS := fun ε => Icc (vneg ε) V₀
    let γ := fun ε v => Ω₀ (Elem.uEps ε,v)/derivWithin (fun v => r₀ (Elem.uEps ε,v)) (oldS ε) v
    let F := fun ε v => ∫ t in (0 : ℝ)..v, (2*|Elem.uEps ε|^(c^2)/γ ε t)^(ε*(2-ε))
    let lo := fun ε => F ε (vneg ε)
    let W := fun ε => F ε V₀
    let V := fun ε => Function.invFunOn (F ε) (oldS ε)
    let _dφ := fun ε w => (1-ε)*φ₀ (Elem.uEps ε,V ε w)
    let _dω := fun ε w => -ε*c^2*(2-ε)*Real.log |Elem.uEps ε|+Real.log (Ω₀ (Elem.uEps ε,V ε w))
    let _dr := fun ε w => r₀ (Elem.uEps ε,V ε w)
    ∀ eps ∈ Ioo 0 δ,
    let t := uEps eps
    let Vneg := vneg eps
    let L := b0VGamma n t
    let a := phiCenterLog (cEps c eps)
    let hi := W eps
    uIn < t ∧ L < Vneg ∧ Vneg < 0 ∧ lo eps < 0 ∧ 0 < hi ∧ hi ≤ 1 ∧
    IsIncrDiffeoOn 4 (F eps) (V eps) (oldS eps) (Icc (lo eps) hi) ∧
    ∃ K J O G : ℝ → ℝ, ∃ XL : ℝ → ℝ × ℝ × ℝ,
    let X := K V₀
    ∃ d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
      (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
    IsMaximalBackwardDevelopment d ∧
    (∀ V, HasDerivAt K (J V) V ∧ 0 < J V) ∧
    EqOn K (GammaCe.inverseOutgoingChart n) (Icc L (b0VC n Λ t)) ∧
    IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc L V₀)) (Icc L V₀) (Icc t X) ∧
    (∃ η > 0, MixedData 3 Λ uIn t X η a XL d.lapse d.radius d.scalar) ∧
    (∀ V ∈ Icc L V₀,
      d.radius (t,K V) = r₀ (t,V) ∧ d.lapse (t,K V)*J V = G V ∧
      d.scalar (t,K V) = (1-eps)*φ₀ (t,V)) ∧
    (∀ V ∈ Ico L 0,
      G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V)) ∧
    ContDiffOn ℝ ∞ O (Ico t 0) ∧ (∀ x ∈ Ico t 0, 0 < O x) ∧ O t = 1 ∧
    (∀ x ∈ Ico t 0, HasDerivWithinAt (fun s => Real.log (O s))
      (interiorLapseCoefficient t eps (fun s => r₀ (t,b0Vchart n s))
        (fun s => φ₀ (t,b0Vchart n s)) x) (Ico t 0) x) ∧
    d.domain = kM uIn t X ∧
    (∀ B ∈ Icc 0 V₀, ∀ N : Set (ℝ × ℝ),
      ∃ M : ℝ, (∀ p ∈ (d.domain ∩ kM uIn t (K B)) \ N, d.lapse p ≤ M) ∧
        (∀ p ∈ d.domain ∩ (kM uIn t X ∩ {p | K 0 ≤ p.2}), d.lapse p ≤ M)) ∧
    ∃ cPos > 0, (∀ p ∈ d.domain, cPos ≤ partialV d.domain d.radius p ∧
      cPos*(p.2-p.1) ≤ d.radius p) ∧
    ∃ Ωe re φe : ℝ × ℝ → ℝ,
      let Q := kR uIn t 0 hi
      let χ := K ∘ V eps
      IsDoubleNullSolution 3 Λ Q Ωe re φe ∧
      (∀ p ∈ Q, Ωe p = paperChartLapse (Icc 0 hi) χ d.lapse p ∧
        re p = paperChartField χ d.radius p ∧ φe p = paperChartField χ d.scalar p) ∧
      ∀ p ∈ Q, 0 < re p ∧ Cext⁻¹*|p.1|^(c^2+2) ≤ partialV Q re p ∧
        partialV Q re p ≤ Cext*|p.1|^(c^2+2) ∧ re p ≤ Cext*|p.1| ∧
        Cext⁻¹*|p.1|^(c^2) ≤ Ωe p ∧ Ωe p ≤ Cext*|p.1|^(c^2) ∧
        |partialV Q φe p| ≤ CP*|p.1|^(c^2+1) ∧
        |partialV Q (fun z => Real.log (Ωe z)) p| ≤ CP*|p.1|^(c^2+1) := by
  obtain ⟨U,hU,Vstar,hVstar,Cext,hCext,CP,hCP,hSize⟩ :=
    prescribed_strip_exterior_with_first_rows hn hΛ heta heta1 A hA C_H hCH
  obtain ⟨US,hUS,eS,heS,_,hSeam⟩ := strip2G_sourceSeamBetween n hn hΛ
  refine ⟨min U US,lt_min hU hUS,Vstar,hVstar,Cext,hCext,CP,hCP,?_⟩
  intro uIn hu V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt c hAdata B F₀ hΩlim hRlim hφlim
  have huU : uIn ∈ Ico (-U) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huS : |uIn| ≤ US := by
    rw [abs_of_neg hu.2]
    exact (neg_le.mp hu.1).trans (min_le_right _ _)
  obtain ⟨δ,hδ,hSolution⟩ :=
    hSize uIn huU V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt hAdata B F₀ hΩlim hRlim hφlim
  refine ⟨min δ eS,lt_min hδ heS,?_⟩
  intro vneg oldS γ F lo W V dφ dω dr eps he t Vneg L a hi
  have hpδ : eps ∈ Ioo 0 δ := ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hut,hlo,hhi,hhi1,Ωs,rs,φs,hStrip,
    ⟨K,J,O,G,XL,d,hMax,hJ,hK,hChart,hData,hTrace,hNeg,hO,hOpos,hO0,hORay,
      D,E,hEDom,hEO,hER,hEF,hV,hW0,hFull,hLeft,hEq,hCover,hΩs,hrs,hφs⟩,
    m,hmMax,hmDom,hm,hEst⟩ := hSolution eps hpδ
  obtain ⟨htv,hvb,hb,hLV,_⟩ :=
    hSeam uIn hu.2 huS eps he.1 (he.2.le.trans (min_le_right _ _)) hut
  obtain ⟨hK0,hSlope,D',E',hEO',hER',hETrace⟩ :=
    bnasm_prescribed_cone_closure hn hΛ hut htv hvb hb hV₀.1 hBG hExt hJ hK hChart d
      (fun x hx => ⟨(hTrace x hx).1,(hTrace x hx).2.2⟩)
  obtain ⟨η,hη,hMixed⟩ := hData
  let w := tildeV eps (c^2) |t| (fun x => E.OmegaSq (t,x)/partialV E.domain E.radius (t,x))
  let fi := Function.invFunOn w (Icc Vneg 0)
  let χ := K ∘ V eps
  have hwLo : w Vneg = lo eps := hEq (show Vneg ∈ Icc Vneg 0 from ⟨le_rfl,hV.le⟩)
  have hStrip' : IsDoubleNullSolution 3 Λ (strip2 uIn t (lo eps)) Ωs rs φs := hStrip
  rw [← hwLo,hΩs,hrs,hφs] at hStrip'
  have hIncoming := bnasm_attained_integral_seam (q := c^2) hV hV₀.1.le E
    (fun x => (hJ x).1) d.lapse d.radius d.scalar hStrip'
  have hIncoming' : ∀ u ∈ Icc uIn t, 0 < Ωs (u,0) ∧
      Ωs (u,0) = paperChartLapse (Icc (lo eps) 0) (K ∘ fi) d.lapse (u,0) ∧
      rs (u,0) = paperChartField (K ∘ fi) d.radius (u,0) ∧
      φs (u,0) = paperChartField (K ∘ fi) d.scalar (u,0) := by
    rw [hΩs,hrs,hφs,← hwLo]
    exact hIncoming
  have hNorm := bnasm_full_integral_outgoing_lapse (n := n) hV hV₀.1 E'
  dsimp only at hNorm
  rw [hEO',hER'] at hNorm
  let XE := fun z => (dr eps z,dω eps z,dφ eps z)
  have hOutgoing (z : ℝ) (hz : z ∈ Icc 0 hi) :
      Real.exp (XE z).2.1 = paperChartLapse (Icc 0 hi) χ d.lapse (t,z) ∧
      (XE z).1 = paperChartField χ d.radius (t,z) ∧
      (XE z).2.2 = paperChartField χ d.scalar (t,z) := by
    let x := V eps z
    have hz' : z ∈ Icc (lo eps) hi := ⟨hlo.le.trans hz.1,hz.2⟩
    have hx := hFull.mapsTo_inv hz'
    have hChain := (hJ x).1.comp_hasDerivWithinAt z
      (hFull.symm.hasDerivWithinAt (by norm_num) hz')
    have hDer := hChain.derivWithin (hFull.uniqueDiffOn' _ hz')
    have hChi : derivWithin χ (Icc 0 hi) z = J x * (derivWithin (F eps) (oldS eps) x)⁻¹ := by
      rw [derivWithin_subset (Icc_subset_Icc hlo.le le_rfl)
        (uniqueDiffOn_Icc hhi z hz) hChain.differentiableWithinAt]
      exact hDer.trans (congrArg (fun y => J x * y) (hFull.derivWithin_inv_eq (by norm_num) hz'))
    have hLapse := (hNorm x hx).2
    change E'.OmegaEpsSq (t,x) / derivWithin (F eps) (oldS eps) x =
      |t|^(-eps*c^2*(2-eps))*Ω₀ (t,x) at hLapse
    rw [hETrace x hx] at hLapse
    have hΩPos : 0 < Ω₀ (t,x) := by
      rw [← hEO]
      exact E.solution.2.2.2.2.2.1 _ (E.cone x hx)
    have hScale := Real.rpow_pos_of_pos (abs_pos.mpr (uEps_neg he.1).ne) (-eps*c^2*(2-eps))
    have hTrace' := hTrace x ⟨hLV.le.trans hx.1,hx.2⟩
    refine ⟨?_,hTrace'.1.symm,hTrace'.2.2.symm⟩
    change Real.exp (-eps*c^2*(2-eps)*Real.log |t|+Real.log (Ω₀ (t,x))) =
      d.lapse (t,K x)*derivWithin χ (Icc 0 hi) z
    rw [← Real.log_rpow (abs_pos.mpr (uEps_neg he.1).ne),← Real.log_mul hScale.ne' hΩPos.ne',
      Real.exp_log (mul_pos hScale hΩPos),hChi,← mul_assoc,← div_eq_mul_inv]
    exact hLapse.symm
  obtain ⟨hDom,hMatch,M,hM⟩ :=
    bnasm_attach_integral_exterior hΛ hut hLV.le hV hV₀.1 hlo hhi hChart hK0 hFull hW0
      rfl hLeft hEq hMixed hSlope d hMax hCover hIncoming' hOutgoing m hm
      (fun p hp => (hEst p hp).1)
  obtain ⟨cPos,hcPos,hRadius⟩ := bndO1_radius_bounds_from_data hΛ hMixed hSlope d
  exact ⟨hut,hLV,hV,hlo,hhi,hhi1,hFull,K,J,O,G,XL,d,hMax,hJ,hK,hChart,⟨η,hη,hMixed⟩,hTrace,hNeg,hO,hOpos,hO0,hORay,
    hDom,(fun B hB N => ⟨M,fun p hp => hM p hp.1.1,fun p hp => hM p hp.1⟩),
    cPos,hcPos,hRadius,m.lapse,m.radius,m.scalar,hm,hMatch,hEst⟩

end CriticalCollapse.BnChainB
