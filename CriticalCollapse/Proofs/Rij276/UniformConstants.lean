module

public import CriticalCollapse.Proofs.Rij276.Constants
public import CriticalCollapse.Proofs.Riabc272.Uniform

@[expose] public section
namespace CriticalCollapse.Rij276
open Set Riabc272

/-- Graph node RR-63A-C1, uniform constants (RR-63A-CLOSE L258–260):
one C(n,|Lambda|)>0 controls every explicit coefficient in clauses
6.1–6.8, and one U(n,|Lambda|)>0 enforces the RIA source threshold.
Both are quantified before the admissible parameters or solution fields. -/
theorem rr63aC1_uniform_constants {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, ∀ p ∈ campaignParameters n Λ,
      4*radiusConstant Λ p.1 ≤ C ∧ 2*Real.sqrt (energyConstant Λ p.1 p.2) ≤ C ∧
      8*weightedConstant Λ p.1 p.2 ≤ C ∧ scalarUConstant Λ p.1 p.2 ≤ C ∧
      scalarVConstant Λ p.1 p.2 ≤ C ∧ lapseVConstant Λ p.1 p.2 ≤ C ∧
      lapseUConstant Λ p.1 p.2 ≤ C ∧ 3*(1+lapseVConstant Λ p.1 p.2) ≤ C ∧
      3*(1+lapseUConstant Λ p.1 p.2) ≤ C ∧ 6*|Λ| *(2+lapseVConstant Λ p.1 p.2) ≤ C ∧
      ((3/2)*|Λ| *(2+lapseUConstant Λ p.1 p.2)/(1-p.1)) ≤ C ∧
      U ≤ bootstrapThreshold Λ p.1 p.2 := by
  let A : Set (ℝ × ℝ) := {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2}
  let S := campaignParameters n Λ
  let B := fun p : ℝ × ℝ => 1+4*radiusConstant Λ p.1+2*Real.sqrt (energyConstant Λ p.1 p.2)+
    8*weightedConstant Λ p.1 p.2+scalarUConstant Λ p.1 p.2+scalarVConstant Λ p.1 p.2+
    lapseVConstant Λ p.1 p.2+lapseUConstant Λ p.1 p.2+3*(1+lapseVConstant Λ p.1 p.2)+
    3*(1+lapseUConstant Λ p.1 p.2)+6*|Λ| *(2+lapseVConstant Λ p.1 p.2)+
    (3/2)*|Λ| *(2+lapseUConstant Λ p.1 p.2)/(1-p.1)
  obtain ⟨hSc,hSA⟩ := riaBc_campaign_compact (by omega : 2 ≤ n) hΛ
  obtain ⟨_,_,U,hU,hSource⟩ := riaBc_campaign_constants (by omega : 2 ≤ n) hΛ
  obtain ⟨hR,hE,_⟩ := riaBc_constants_continuous Λ
  obtain ⟨hW,hCu,hCv,hLv,hLu⟩ := rr63aC1_constants_continuous Λ
  have hDv : ContinuousOn (fun p : ℝ × ℝ => 3*(1+lapseVConstant Λ p.1 p.2)) A :=
    (continuousOn_const.add hLv).const_mul 3
  have hDu : ContinuousOn (fun p : ℝ × ℝ => 3*(1+lapseUConstant Λ p.1 p.2)) A :=
    (continuousOn_const.add hLu).const_mul 3
  have hRv : ContinuousOn (fun p : ℝ × ℝ => 6*|Λ| *(2+lapseVConstant Λ p.1 p.2)) A :=
    (continuousOn_const.add hLv).const_mul (6*|Λ|)
  have hRu : ContinuousOn (fun p : ℝ × ℝ => (3/2)*|Λ| *(2+lapseUConstant Λ p.1 p.2)/(1-p.1)) A :=
    ((continuousOn_const.add hLu).const_mul ((3/2)*|Λ|)).div
      (continuousOn_const.sub continuousOn_fst)
      (fun p hp => by change 1-p.1 ≠ 0; linarith [hp.2.1])
  have hBc : ContinuousOn B A :=
    (((((((((((continuousOn_const.add (hR.const_mul 4)).add (hE.sqrt.const_mul 2)).add
      (hW.const_mul 8)).add hCu).add hCv).add hLv).add hLu).add hDv).add hDu).add hRv).add hRu)
  have hcoeff (p : ℝ × ℝ) (hp : p ∈ A) :
      4*radiusConstant Λ p.1 ≤ B p ∧ 2*Real.sqrt (energyConstant Λ p.1 p.2) ≤ B p ∧
      8*weightedConstant Λ p.1 p.2 ≤ B p ∧ scalarUConstant Λ p.1 p.2 ≤ B p ∧
      scalarVConstant Λ p.1 p.2 ≤ B p ∧ lapseVConstant Λ p.1 p.2 ≤ B p ∧
      lapseUConstant Λ p.1 p.2 ≤ B p ∧ 3*(1+lapseVConstant Λ p.1 p.2) ≤ B p ∧
      3*(1+lapseUConstant Λ p.1 p.2) ≤ B p ∧ 6*|Λ| *(2+lapseVConstant Λ p.1 p.2) ≤ B p ∧
      ((3/2)*|Λ| *(2+lapseUConstant Λ p.1 p.2)/(1-p.1)) ≤ B p := by
    obtain ⟨hw,hu,hv,_,_,hlv,hlu⟩ := rr63aC1_constants_nonneg (Λ := Λ) hp.1 hp.2.1 hp.2.2
    have hr : 0 ≤ radiusConstant Λ p.1 := by unfold radiusConstant; positivity
    have he : 0 ≤ Real.sqrt (energyConstant Λ p.1 p.2) := Real.sqrt_nonneg _
    have hdv : 0 ≤ 3*(1+lapseVConstant Λ p.1 p.2) := by positivity
    have hdu : 0 ≤ 3*(1+lapseUConstant Λ p.1 p.2) := by positivity
    have hrv : 0 ≤ 6*|Λ| *(2+lapseVConstant Λ p.1 p.2) := by positivity
    have hru : 0 ≤ (3/2)*|Λ| *(2+lapseUConstant Λ p.1 p.2)/(1-p.1) := by have := hp.2.1; positivity
    dsimp only [B]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  by_cases hne : S.Nonempty
  · obtain ⟨p₀,hp₀,hmax⟩ := hSc.exists_isMaxOn hne (hBc.mono hSA)
    let C := max 1 (B p₀)
    refine ⟨C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),U,hU,?_⟩
    intro p hp
    have hBC : B p ≤ C := (hmax hp).trans (le_max_right _ _)
    obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := hcoeff p (hSA hp)
    exact ⟨a.trans hBC,b.trans hBC,c.trans hBC,d.trans hBC,e.trans hBC,f.trans hBC,
      g.trans hBC,h.trans hBC,i.trans hBC,j.trans hBC,k.trans hBC,(hSource p hp).2.2.2⟩
  · exact ⟨1,zero_lt_one,U,hU,fun p hp => (hne ⟨p,hp⟩).elim⟩

end CriticalCollapse.Rij276
