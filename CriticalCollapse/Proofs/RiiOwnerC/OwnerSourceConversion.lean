module

public import CriticalCollapse.Proofs.RiiOwnerC.OwnerSourceRows

@[expose] public section
namespace CriticalCollapse.RiiOwnerC
open Set Filter Topology Calc Riia291

/-- Frozen Region II source-table algebra (arXiv v1 L.1594--1648): convert
the full actual-source estimate table into the literal A1--A4 and Section
4.3.2 clauses, retaining the full inputs and a common enlarged coefficient. -/
theorem owner_source_table (n : ℕ) (hn : 4 ≤ n) (c Λ uIn : ℝ)
    {A B C : ℝ} (hB : 0 < B) (hBC : B ≤ C)
    {Ω0 r0 φ0 : ℝ × ℝ → ℝ}
    (hRows :
      let RI := regionI c Λ uIn
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      let θC : ℝ → ℝ := fun v => Real.sqrt (r0 (uCurve c Λ v,v)) *
        partialV RI φ0 (uCurve c Λ v,v) / partialV RI r0 (uCurve c Λ v,v)
      let φC : ℝ → ℝ := fun u => φ0 (u,vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let ψ : ℝ × ℝ → ℝ := fun q => φ0 (Eiib299.chartW n q) - φa (Eiib299.chartW n q)
      ∀ p ∈ regionII c Λ uIn,
        let W := (|p.2|^(c^2)*|p.1|^(-c^2)+|p.1|^(2:ℕ))⁻¹
        let T := 1+|p.1|^(c^2+2)*|p.2|^(-c^2)
        let P := |p.1|^(c^2)*|p.2|^(-c^2)
        let γ := Ω0 p / partialV D r0 p
        let I := ∫ v in vCurve c Λ p.1..p.2, Ω0 (p.1,v)*r0 (p.1,v)
        let R := regionIIRect n c Λ uIn p.1 (coordV n p.2)
        let E1 := (∫ V in coordV n (vCurve c Λ p.1)..coordV n p.2, partialV R ψ (p.1,V)^2) +
          regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1|⁻¹ * partialV R ψ q^2)
        let E2 := ∫ u in p.1..uCurve c Λ p.2, |u|^(c^2)*partialU R ψ (u,coordV n p.2)^2
        (B⁻¹*W ≤ γ ∧ γ ≤ B*W) ∧
        (B⁻¹*T ≤ partialV D r0 p ∧ partialV D r0 p ≤ B*T) ∧
        (Ω0 p = γ*partialV D r0 p ∧ B⁻¹*P ≤ Ω0 p ∧ Ω0 p ≤ B*P) ∧
        |r0 p+p.1/2| ≤ B*|p.1|^(c^2+2) ∧
        |partialU D r0 p+1/2| ≤ A*|p.1|^(2:ℕ)+|Λ|/2*I ∧
        A*|p.1|^(2:ℕ)+|Λ|/2*I ≤ B*|p.1|^(2:ℕ) ∧
        (∃ e : ℝ, |e| ≤ B*|p.1|^(2-alphaC c) ∧
          γ = ((4:ℝ)^(2*c^2-1/2)*|p.2|^(c^2)*|p.1|^(-c^2) +
            |Λ|/(4*(c^2+2))*|p.1|^(2:ℕ))⁻¹*(1+e)) ∧
        (∃ e : ℝ, |e| ≤ B*|p.1|^(2-alphaC c) ∧ γ = gammaA c Λ p*(1+e)) ∧
        (∃ e : ℝ, |e| ≤ B*|p.1|^(2-alphaC c) ∧ partialV D r0 p = dvRA c Λ p*(1+e)) ∧
        E1 ≤ (1/2)*|p.1|^(delta1 n) ∧
        (∀ V ∈ Icc (coordV n (vCurve c Λ p.1)) (coordV n p.2),
          (∫ u in p.1..uCurve c Λ (-|V|^(2*n)), |u|^(c^2)*partialU R ψ (u,V)^2) ≤
            (1/2)*|p.1|^(delta2 n)) ∧
        |γ-gammaA c Λ p| ≤ (1/2)*|p.1|^((2-alphaC c)/2)*W ∧
        |partialV D r0 p-dvRA c Λ p| ≤ (1/2)*|p.1|^((2-alphaC c)/2)*T ∧
        E1 ≤ B*|p.1|^(2+(4*(n:ℝ)-1)/(4*(n:ℝ)^2)) ∧
        E2 ≤ B*|p.1|^((5*(n:ℝ)-1)/(2*(n:ℝ)^2)) ∧
        let ξ := γ / (Ω0 (p.1,vCurve c Λ p.1) / partialV D r0 (p.1,vCurve c Λ p.1))
        let lr := fun q => Real.log (partialV D r0 q)
        |partialU D lr p - -(|p.1|^(1-alphaC c)*ξ)| ≤
          B*(|(|p.1|^(1-alphaC c)*ξ)| *|p.1|^(2-alphaC c)) ∧
        |partialU D lr p - -(|p.1|^(1-alphaC c)*ξ)| ≤ B*|p.1|^(1-alphaC c) ∧
        |(r0 p)⁻¹*partialU D r0 p-(-p.1/2)⁻¹*(-(1/2))| ≤ B*|p.1|^(c^2) ∧
        |(r0 p)⁻¹*partialV D r0 p-(-p.1/2)⁻¹*dvRA c Λ p| ≤
          B*(|p.1|^(1-alphaC c)*(1+|p.1|^(c^2+2)*|p.2|^(-c^2)))) :
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      let R := regionII c Λ uIn
      let RV := regionIIV n c Λ uIn
      let α := alphaC c
      let N : ℝ := n
      let γ : ℝ × ℝ → ℝ := fun q => Ω0 q / partialV D r0 q
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γ (q.1, vCurve c Λ q.1)
      let lr : ℝ × ℝ → ℝ := fun q => Real.log (partialV D r0 q)
      let γB : ℝ × ℝ → ℝ := fun q =>
        ((4 : ℝ) ^ (2*c^2-1/2)*|q.2|^(c^2)*|q.1|^(-c^2)+
          |Λ|/(4*(c^2+2))*|q.1|^2)⁻¹
      let uCV : ℝ → ℝ := fun W => uCurve c Λ (-|W|^(2*n))
      let RI := regionI c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r0 (uCurve c Λ v,v)) *
        partialV RI φ0 (uCurve c Λ v,v) / partialV RI r0 (uCurve c Λ v,v)
      let φC : ℝ → ℝ := fun u => φ0 (u,vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let w : ℝ × ℝ → ℝ × ℝ := fun q => (q.1,-|q.2|^(2*n))
      let ψ : ℝ × ℝ → ℝ := fun q => φ0 (w q)-φa (w q)
      let VC := fun u => coordV n (vCurve c Λ u)
      (∀ p ∈ RV,
        let E := regionIIRect n c Λ uIn p.1 p.2
        let eU := partialU E ψ
        let eV := partialV E ψ
        -- (A1 II), with delta_1 fixed at L.1654
        (∫ W in VC p.1..p.2, eV (p.1, W) ^ 2) +
            (∫ u' in p.1..uCV p.2, ∫ W in VC u'..p.2, |u'|⁻¹ * eV (u', W) ^ 2) ≤
          |p.1| ^ (2 + (4 * N - 1) / (8 * N ^ 2)) ∧
        -- (A2 II), with delta_2 fixed at L.1677
        (∫ u' in p.1..uCV p.2, |u'| ^ (c ^ 2) * eU (u', p.2) ^ 2) ≤
          |p.1| ^ ((5 * N - 1) / (4 * N ^ 2))) ∧
      (∀ p ∈ R,
        -- (A3 II)
        |γ p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - α) / 2) *
            (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        -- (A4 II)
        |partialV D r0 p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - α) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) ∧
      (∀ p ∈ R,
        -- `preliminary bounds II`
        C⁻¹ * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ≤ γ p ∧
        γ p ≤ C * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        C⁻¹ * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) ≤ partialV D r0 p ∧
        partialV D r0 p ≤ C * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) ∧
        C⁻¹ * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)) ≤ Ω0 p ∧
        Ω0 p ≤ C * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)) ∧
        -- `preliminary bounds r0 II`
        |r0 p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
        -- `preliminary bounds du r0 II`
        |partialU D r0 p + 1 / 2| ≤ C * |p.1| ^ 2 ∧
        -- `approx formula for gamma in RII`
        |γ p - γB p| ≤ C * (|γB p| * |p.1| ^ (2 - α)) ∧
        |γ p - gammaA c Λ p| ≤ C * (|gammaA c Λ p| * |p.1| ^ (2 - α)) ∧
        -- `du log dv r0 using xi approx`
        |partialU D lr p - -(|p.1| ^ (1 - α) * ξ p)| ≤
          C * (|(|p.1| ^ (1 - α) * ξ p)| * |p.1| ^ (2 - α)) ∧
        |partialU D lr p - -(|p.1| ^ (1 - α) * ξ p)| ≤ C * |p.1| ^ (1 - α) ∧
        -- `improved A4 II`
        |partialV D r0 p - dvRA c Λ p| ≤ C * (|dvRA c Λ p| * |p.1| ^ (2 - α)) ∧
        -- L.1645
        |(r0 p)⁻¹ * partialU D r0 p - (-p.1 / 2)⁻¹ * (-(1 / 2))| ≤ C * |p.1| ^ (c ^ 2) ∧
        -- L.1648
        |(r0 p)⁻¹ * partialV D r0 p - (-p.1 / 2)⁻¹ * dvRA c Λ p| ≤
          C * (|p.1| ^ (1 - α) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)))) := by
  have hCi : C⁻¹ ≤ B⁻¹ := inv_anti₀ hB hBC
  have upF {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ B*x) : y ≤ C*x :=
    hy.trans (mul_le_mul_of_nonneg_right hBC hx)
  have loF {x y : ℝ} (hx : 0 ≤ x) (hy : B⁻¹*x ≤ y) : C⁻¹*x ≤ y :=
    (mul_le_mul_of_nonneg_right hCi hx).trans hy
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := hp
    have hB := hRows q hq
    obtain ⟨_,_,_,_,_,_,_,_,_,h1,h2,_⟩ := hB
    have h1' := h1.trans (show (1/2:ℝ)*|q.1|^(Riia291.delta1 n) ≤ |q.1|^(Riia291.delta1 n) by
      nlinarith only [Real.rpow_nonneg (abs_nonneg q.1) (Riia291.delta1 n)])
    have h2' := (h2 (coordV n q.2) ⟨by
      exact ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn
        (q.1,coordV n q.2)).mp ⟨q,hq,rfl⟩).2.2.1,le_rfl⟩).trans
      (show (1/2:ℝ)*|q.1|^(Riia291.delta2 n) ≤ |q.1|^(Riia291.delta2 n) by
        nlinarith only [Real.rpow_nonneg (abs_nonneg q.1) (Riia291.delta2 n)])
    simpa only [Riia291.delta1,Riia291.delta2,Riia291.regionIntegral,Eiib299.chartW,
      SmallB151.negPow_coordV (by omega : 1 ≤ n) hq.2.2.2.le,Prod.mk.eta] using And.intro h1' h2'
  · intro p hp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h3,h4,_⟩ := hRows p hp
    have hh : (1/2:ℝ)*|p.1|^((2-alphaC c)/2) ≤ |p.1|^((2-alphaC c)/2) := by
      nlinarith only [Real.rpow_nonneg (abs_nonneg p.1) ((2-alphaC c)/2)]
    exact ⟨h3.trans (mul_le_mul_of_nonneg_right hh (by positivity)),
      h4.trans (mul_le_mul_of_nonneg_right hh (by positivity))⟩
  · intro p hp
    obtain ⟨⟨g1,g2⟩,⟨v1,v2⟩,⟨_,o1,o2⟩,rerr,ru1,ru2,⟨e1,he1,ee1⟩,
      ⟨e2,he2,ee2⟩,⟨e3,he3,ee3⟩,_,_,_,_,_,_,l1,l2,a1,a2⟩ := hRows p hp
    have rel {x y e : ℝ} (he : |e| ≤ B*|p.1|^(2-alphaC c)) (ee : x=y*(1+e)) :
        |x-y| ≤ C*(|y| *|p.1|^(2-alphaC c)) := by
      rw [ee,show y*(1+e)-y=y*e by ring,abs_mul]
      simpa only [mul_assoc,mul_left_comm] using
        mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right hBC (by positivity))) (abs_nonneg y)
    refine ⟨loF (by positivity) g1,upF (by positivity) g2,loF (by positivity) v1,
      upF (by positivity) v2,loF (by positivity) o1,upF (by positivity) o2,?_,
      upF (by positivity) (ru1.trans ru2),rel he1 ee1,rel he2 ee2,
      upF (by positivity) l1,upF (by positivity) l2,rel he3 ee3,
      upF (by positivity) a1,upF (by positivity) a2⟩
    simpa only [neg_div,sub_neg_eq_add] using upF (by positivity) rerr

end CriticalCollapse.RiiOwnerC
