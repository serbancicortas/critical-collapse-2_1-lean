module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.PrescribedSeam
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.FullBackground
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.FrozenDefinitions
import CriticalCollapse.Proofs.Eps290.Approximate
import CriticalCollapse.Proofs.MiscBGB.SourceSeam

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 BdFam Elem Geom Gt36 NCData RiEps Rrx294

/-- The first-strip comparisons on exactly the lower fields and full
background of the refrozen proposition. All constants precede the cone. -/
theorem regionIIEpsilonPart2_frozenAllTimeSeam {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    let c := b0c n
    ∃ η₀ > 0, ∀ η ∈ Ioc (0:ℝ) η₀, ∃ C₄ > 0, ∃ U > 0, ∃ e > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Cbg, ∀ Ω r φ ΩV rV φV,
      IsSection3to5Background n c Λ uIn V₀ Cbg Ω r φ ΩV rV φV →
      let Ob := fun p : ℝ × ℝ => if p.2 < 0 then 2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1)*
        Ω (p.1,-|p.2|^(2*(n:ℝ))) else ΩV p
      let rb := fun p : ℝ × ℝ => if p.2 < 0 then r (p.1,-|p.2|^(2*(n:ℝ))) else rV p
      let fb := fun p : ℝ × ℝ => if p.2 < 0 then φ (p.1,-|p.2|^(2*(n:ℝ))) else φV p
      let Db := b0D uIn
      let R := rb ∘ toUV n
      let F := fb ∘ toUV n
      ∀ ε ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
        let t := uEpsVal ε
        let v := vCurve ((1-ε)*c) Λ t
        let V := coordV n v
        let D1 := regionIEpsSet c Λ uIn ε ∪ regionIIEpsS1Set c Λ uIn ε
        ∀ Oe re fe, IsDoubleNullSolution 3 Λ D1 Oe re fe →
        HasCenterData D1 (phiCenterLog ((1-ε)*c)) Oe re fe →
        (∀ z, (t,z) ∈ D1 → re (t,z) = r (t,z) ∧ fe (t,z) = (1-ε)*φ (t,z)) →
        (∀ p ∈ D1, 0 < partialV D1 re p) →
        ∀ u ∈ Icc uIn t,
          (∀ q : KFamily, |q.value D1 Oe re fe (u,v) - q.scale ε*q.value Db (paperLapse n Ob) R F (u,v)| ≤
            C₄*(ε*|u|^(-q.weight-η) + ε*|V| * |u|^(-10:ℝ))) ∧
          |bondiGammabar D1 re (u,v)-bondiGammabar Db R (u,v)| ≤ C₄*ε*|u|^(2-η) ∧
          |partialU D1 fe (u,v)-(1-ε)*partialU Db F (u,v)| ≤ C₄*ε*|u|^(1-alphaC c-η) := by
  intro c
  obtain ⟨η₀,hη₀,all⟩ := regionIIEpsilonPart2_prescribedSeam hn hΛ
  refine ⟨η₀,hη₀,?_⟩
  intro η hη
  obtain ⟨C,hC,US,hUS,eS,heS,seam⟩ := all η hη
  obtain ⟨UB,hUB,background⟩ := regionIIEpsilonPart2_fullBackground n hn Λ hΛ
  obtain ⟨UD,hUD,domain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  obtain ⟨UG,hUG,geo⟩ := epsilonRegion_uniform_order hn hΛ
  let U := min US (min UB (min UD UG))
  let e := min eS (1/16)
  refine ⟨C,hC,U,lt_min hUS (lt_min hUB (lt_min hUD hUG.1)),e,lt_min heS (by norm_num),?_⟩
  intro uIn hu V₀ hV Cbg Ω r φ ΩV rV φV hbg Ob rb fb Db R F ε he t v V D1 Oe re fe hs hce htr hv
  have cone {L : ℝ} (h : U ≤ L) : uIn ∈ Ico (-L) 0 := ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have cut {z : ℝ} (h : e ≤ z) : ε ∈ Ioo 0 (min z (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ h)⟩
  obtain ⟨_,sol,pos,hVeq,hPaper⟩ := background uIn (cone (by simp [U,min_le_iff])) V₀ hV Cbg Ω r φ ΩV rV φV hbg
  have dom := domain c (b0c_sq_eq n hn) uIn (cone (by simp [U,min_le_iff]))
  have center := (regionIIEpsilonPart2_fullBackgroundPredicate hΛ hbg dom hVeq hPaper).2.1
  rw [dom] at center
  have h16 := cut (z := 1/16) (by simp [e,min_le_iff])
  obtain ⟨hut,wider,_⟩ := geo c (b0c_sq_eq n hn) uIn (cone (by simp [U,min_le_iff])) ε h16
  have ht : t < 0 := uEps_neg he.1
  have hpar : cEps c ε ≠ 0 := mul_ne_zero (by linarith only [h16.2.trans_le (min_le_left _ _)]) (b0Par_c_pos n hn).ne'
  have curve (u : ℝ) : vCurveEps c Λ ε u = vCurve ((1-ε)*c) Λ u := congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε) u
  have terminal : epsilonSeam c Λ ε = v := curve t
  have neg : v < 0 := terminal ▸ vCurveEps_neg c Λ ε _ hΛ hpar ht
  have cap {u : ℝ} (hu' : u ≤ t) : vCurve ((1-ε)*c) Λ u ≤ v := by
    rw [← curve,← terminal]
    exact MiscBGB.epsilon_curve_monotone hΛ hpar (hu'.trans_lt ht) ht hu'
  have hD : D1 = kM uIn t v := by
    ext p
    constructor
    · rintro (h | h)
      · exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans (cap h.2.1)⟩
      · exact ⟨h.1,h.2.1,((wider p.1 ⟨h.1,h.2.1⟩).le.trans ((curve p.1).symm ▸ h.2.2.1)),h.2.2.2⟩
    · intro h
      rcases le_total p.2 (vCurve ((1-ε)*c) Λ p.1) with h' | h'
      · exact Or.inl ⟨h.1,h.2.1,h.2.2.1,h'⟩
      · exact Or.inr ⟨h.1,h.2.1,h',h.2.2.2⟩
  have domQ : D1 = kM uIn t (epsilonSeam c Λ ε) := terminal.symm ▸ hD
  have trace (z : ℝ) (hz : z ∈ Icc t (epsilonSeam c Λ ε)) :
      re (t,z) = R (t,z) ∧ fe (t,z) = (1-ε)*F (t,z) := by
    have hz' : (t,z) ∈ D1 := domQ.symm ▸ (show (t,z) ∈ kM uIn t (epsilonSeam c Λ ε) from ⟨hut.le,le_rfl,hz⟩)
    have hd : (t,z) ∈ Db := ⟨hut.le,hz.1,hz.2.trans_lt (terminal.symm ▸ neg)⟩
    exact ⟨(htr z hz').1.trans (hPaper.2.1 hd).symm,
      (htr z hz').2.trans (congrArg ((1-ε)*·) (hPaper.2.2 hd).symm)⟩
  have posQ := domQ ▸ hv
  have H := seam uIn (cone (min_le_left _ _)) V₀ hV Ob rb fb sol center ε
    (cut (min_le_left _ _)) Oe re fe (domQ ▸ hs) (domQ ▸ hce) trace posQ
  rw [domQ,show V = b0Vchart n v from rfl,← terminal]
  exact H

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_frozenAllTimeSeam
