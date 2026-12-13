module

public import CriticalCollapse.Proofs.Remainder.BootC1Rectangle
public import CriticalCollapse.Proofs.RrChainE.RaySourceUniform
public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.Gt36.BondiFields

@[expose] public section

namespace CriticalCollapse.P66ExtA

open Set Elem Remainder

set_option autoImplicit false

/-- Proposition 6.6, L.2819–2832 and EXTE-CLOSE §§3 and 6.1. On any
eligible fixed common rectangle the incoming lapse estimate follows from
Raychaudhuri on the positive side of the same closed zero edge. The
pointwise bootstrap, energy rows and C1 estimates then hold on that
rectangle at both losses without choosing a replacement width. -/
theorem exteriorDifference_on_fixedRectangle
    (n : ℕ) (hn : 4 ≤ n) {Λ η A CD CSize : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ (2-b0alpha n)/4)
    (hA : 4 ≤ A) (hCD : 0 < CD) (hCSize : 0 < CSize) :
    let q := b0c n^2
    let α := b0alpha n
    ∃ U > 0, U ≤ 1 ∧ ∃ δ > 0, δ ≤ 1 ∧ ∃ C > 0, ∃ KC > 0,
    ∀ {a W ε : ℝ}, a < uEps ε → |a| ≤ U → W ∈ Ioc (0:ℝ) 1 → ε ∈ Ioo (0:ℝ) δ →
    ∀ {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ},
    let b := uEps ε
    let Q := Icc a b ×ˢ Icc 0 W
    IsDoubleNullSolution 3 Λ Q Ω r φ → IsDoubleNullSolution 3 Λ Q ΩE rE φE →
    (∀ p ∈ Q,
      Ω p ≤ CSize*|p.1|^q ∧ ΩE p ≤ CSize*|p.1|^q ∧
      |r p| ≤ CSize*|p.1| ∧ rE p ≤ CSize*|p.1| ∧
      |p.1|/CSize ≤ r p ∧ |p.1|/CSize ≤ rE p ∧
      |partialU Q r p| ≤ CSize ∧ |partialU Q rE p| ≤ CSize ∧
      |partialV Q r p| ≤ CSize*|p.1|^(q+2) ∧ |partialV Q rE p| ≤ CSize*|p.1|^(q+2) ∧
      0 ≤ partialV Q rE p ∧
      |partialU Q φ p| ≤ CSize*|p.1|^(-1:ℝ) ∧ |partialU Q φE p| ≤ CSize*|p.1|^(-1:ℝ) ∧
      |partialV Q φ p| ≤ CSize*|p.1|^(q+1) ∧ |partialV Q φE p| ≤ CSize*|p.1|^(q+1) ∧
      |partialV Q (fun p => Real.log (Ω p)) p| ≤ CSize*|p.1|^(q+1) ∧
      |partialV Q (fun p => Real.log (ΩE p)) p| ≤ CSize*|p.1|^(q+1)) →
    (∀ u ∈ Icc a b,
      |r (u,0)+u/2| ≤ A*|u|^(q+2) ∧
      |partialU Q r (u,0)+1/2| ≤ A*|u|^(q+1) ∧
      abs (partialU Q φ (u,0)-b0c n/|u|) ≤ A*|u|^(1-α)) →
    rE (b,0) = r (b,0) →
    Real.log (ΩE (b,0)) = -ε*q*(2-ε)*Real.log |b|+Real.log (Ω (b,0)) →
    (∀ u ∈ Icc a b,
      |Gt36.bondiGammabar Q rE (u,0)-Gt36.bondiGammabar Q r (u,0)| ≤ CD*ε*|u|^(2-η) ∧
      |partialU Q φE (u,0)-(1-ε)*partialU Q φ (u,0)| ≤ CD*ε*|u|^(1-α-η)) →
    let F := fun p => partialV Q φE p-(1-ε)*partialV Q φ p
    let G := fun p => partialU Q φE p-(1-ε)*partialU Q φ p
    let R := fun p => partialV Q rE p-partialV Q r p
    (∀ p ∈ Q,
      |F p| ≤ C*ε*|p.1|^(q+1-η) ∧ |G p| ≤ C*ε*|p.1|^(1-α-η) ∧
      |Real.log (ΩE p)-Real.log (Ω p)| ≤ C*ε*|p.1|^(-η) ∧ |R p| ≤ C*ε*|p.1|^(q+2-η)) ∧
    ∀ loss : ℝ, loss = η ∨ loss = 2*η → ∀ p ∈ Q,
      ((∫ v in (0:ℝ)..p.2, (F (p.1,v))^2) +
        ∫ u in p.1..b, ∫ v in (0:ℝ)..p.2, (1/|u|)*(F (u,v))^2) ≤ C*ε^2*|p.1|^(2*(q+1-loss)) ∧
      (∫ u in p.1..b, |u| * (G (u,p.2))^2) ≤ C*ε^2*|p.1|^(2*(2-α-loss)) ∧
      |ΩE p-Ω p| ≤ C*ε*|p.1|^(q-loss) ∧ |R p| ≤ C*ε*|p.1|^(q+2-loss) ∧
      |rE p-r p| ≤ KC*ε*|p.1|^(q+2-loss) ∧
      |partialU Q rE p-partialU Q r p| ≤ KC*ε*(|p.1|^(2-loss)+p.2*|p.1|^(q+1-loss)) ∧
      |G p| ≤ KC*ε*|p.1|^(1-α-loss) ∧ |F p| ≤ KC*ε*|p.1|^(q+1-loss) := by
  intro q α
  have hq : (7:ℝ)/8 ≤ q ∧ q < 1 := (b0Par_c_sq_mem n hn).1
  have hα : α = q*(q+1) := rfl
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hgap : 0 < 2-α ∧ 2-α < 1 := (b0Par_two_sub_alpha n hn).2
  have hMargin : 2-α ≤ q+1 := by linarith [hq.1,hgap.2]
  have hEtaQ : η ≤ q := by linarith [hq.1,hgap.2]
  have hEtaGap : η < 2-α := by linarith [hgap.1]
  have hCoeff : |b0c n| ≤ 1 := by
    rw [abs_le]
    have hSq : (b0c n)^2 < 1 := hq.2
    constructor <;> nlinarith [hSq,sq_nonneg (b0c n+1),sq_nonneg (b0c n-1)]
  obtain ⟨UR,hUR,hUR1,δR,hδR,_,Cω,_,hLapse⟩ :=
    RrChainE.rm61omega_uniformSourceRows hA hCD.le hCoeff hα0
      (by linarith [hgap.1]) hMargin
  obtain ⟨B0,hB0,hRay⟩ := hLapse η hη (hEtaQ.trans hq.2.le) (by linarith [hgap.1])
  obtain ⟨UB,hUB,hUB1,δB,hδB,hδB1,C,hC,KC,hKC,hBoot⟩ :=
    exterior_boot_c1_rectangle q α η CSize CD B0 Λ hEtaQ hq.2.le hη hEtaGap
      (by linarith [hq.1,hgap.2]) hCSize hCD hB0
  refine ⟨min UR UB,lt_min hUR hUB,(min_le_right _ _).trans hUB1,
    min δR δB,lt_min hδR hδB,(min_le_right _ _).trans hδB1,C,hC,KC,hKC,?_⟩
  intro a W ε hab ha hW hε Ω r φ ΩE rE φE b Q hSol hSolE hSize hRow hCornerR hCornerLog hEdges
  have hb : b < 0 := uEps_neg hε.1
  have hp (u : ℝ) (hu : u ∈ Icc a b) : (u,0) ∈ Q := ⟨hu,le_rfl,hW.1.le⟩
  have hc := hp b ⟨hab.le,le_rfl⟩
  have hCorner : ΩE (b,0) = |b|^(-ε*(b0c n)^2*(2-ε))*Ω (b,0) := by
    rw [← Real.exp_log (hSolE.2.2.2.2.2.1 _ hc),hCornerLog,Real.exp_add,
      Real.exp_log (hSol.2.2.2.2.2.1 _ hc),
      Real.rpow_def_of_pos (abs_pos.mpr hb.ne),mul_comm (Real.log |b|)]
  have hRad (u : ℝ) (hu : u ∈ Icc a b) :
      |partialU Q rE (u,0)-partialU Q r (u,0)| ≤ CD*ε*|u|^(2-η) := by
    have hg := (hEdges u hu).1
    change |-2*partialU Q rE (u,0)-(-2*partialU Q r (u,0))| ≤ _ at hg
    rw [show ∀ x y : ℝ, -2*x-(-2*y) = -2*(x-y) by intros; ring, abs_mul] at hg
    norm_num at hg
    linarith [abs_nonneg (partialU Q rE (u,0)-partialU Q r (u,0))]
  have hLeading (u : ℝ) (hu : u ∈ Icc a b) :
      |r (u,0)-|u|/2| ≤ A*|u|^(q+2) ∧
      |-partialU Q r (u,0)-1/2| ≤ A*|u|^(q+1) ∧
      abs (partialU Q φ (u,0)-b0c n/|u|) ≤ A*|u|^(1-α) := by
    obtain ⟨hR,hRU,hφ⟩ := hRow u hu
    refine ⟨by simpa only [abs_of_neg (hu.2.trans_lt hb),neg_div,sub_neg_eq_add] using hR,?_,hφ⟩
    rwa [show -partialU Q r (u,0)-1/2 = -(partialU Q r (u,0)+1/2) by ring,abs_neg]
  have haR : -UR ≤ a := by linarith [ha.trans (min_le_left UR UB),neg_abs_le a]
  have hL := hRay Λ a b ε Q Q Ω r φ ΩE rE φE haR hab.le hb hε.1.le
    (hε.2.le.trans (min_le_left δR δB)) hSol hSolE hp hp hLeading hRad
    (fun u hu => (hEdges u hu).2) hCornerR hCorner
  have lower {O R P : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ Q O R P) :
      IsDoubleNullSolution 2 Λ Q O R P :=
    ⟨le_rfl,hs.2.1,hs.2.2.1.of_le (by norm_num),hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  obtain ⟨hPoint,hEnergy,hC1⟩ := hBoot hab hb (ha.trans (min_le_right UR UB)) hW
    ⟨hε.1,hε.2.trans_le (min_le_right δR δB)⟩ (bn01_abs_rpow_neg_two_eps hε.1)
    (lower hSol) (lower hSolE) hSize hCornerR
    (fun u hu => ⟨(hEdges u hu).2,hRad u hu,(hL u hu).2⟩)
  refine ⟨hPoint,?_⟩
  intro loss hLoss p hp'
  obtain ⟨h1,h2,h3,h4,h1',h2',h3',h4'⟩ := hEnergy p hp'
  rcases hLoss with rfl | rfl
  · exact ⟨h1,h2,h3,h4,(hC1 p hp').1⟩
  · exact ⟨h1',h2',h3',h4',(hC1 p hp').2⟩

end CriticalCollapse.P66ExtA
