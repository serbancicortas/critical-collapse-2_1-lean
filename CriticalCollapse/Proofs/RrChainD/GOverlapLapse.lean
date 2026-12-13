module

public import CriticalCollapse.Proofs.RrChainD.GOverlapLapseTrace
public import CriticalCollapse.Proofs.RrChainD.GOverlapLapseError

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe RrChainC Ria279 GarfExact Ri211 Riabc272 Rij276

/-- STRIP2-CLOSE §3.1, repair of the negative Region I portion of the
outgoing cone. The first three logarithmic lapse jets in the literal
source power chart obey the outgoing bounds, including at the endpoints
of any nontrivial closed cone subinterval in Region I. The only
coordinate premise is the undifferentiated source lapse identity. -/
theorem strip2G_regionILapseJets_fixedSign (n : ℕ) (hn : 4 ≤ n)
    (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ))) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω r φ →
      HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω r φ →
      ∀ (u left right : ℝ) (F : ℝ → ℝ), left < right → right < 0 →
      (∀ V ∈ Icc left right, (u,inverseOutgoingChart n V) ∈ regionI c Λ uIn) →
      (∀ V ∈ Icc left right, F V =
        Real.log ((2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*Ω (u,inverseOutgoingChart n V))) →
      ∀ V ∈ Icc left right,
        |iteratedDerivWithin 1 F (Icc left right) V| ≤ C*(|V|^((n : ℝ)-1)*|u|^(-(1 : ℝ)/2)) ∧
        |iteratedDerivWithin 2 F (Icc left right) V| ≤ C*(|V|^((n : ℝ)-2)*|u|^(-(1 : ℝ)/2)) ∧
        |iteratedDerivWithin 3 F (Icc left right) V| ≤ C*(|V|^((n : ℝ)-3)*|u|^(-(1 : ℝ)/2)) := by
  have hcB := Phia285.canonicalParameter_bounds hn hc
  obtain ⟨UE,hUE,CE,hCE,HE⟩ := strip2G_regionILapseError_fixedSign n hn c Λ hΛ hc
  obtain ⟨US,hUS,HS⟩ := regionI_higherSmoothness5 c Λ hΛ hcB.1 hcB.2.1
  obtain ⟨CG,hCG,HG⟩ := strip2Dt_garfPowerBounds n hn
  let U := min UE US
  refine ⟨U,lt_min hUE hUS,CE+2*CG,by positivity,?_⟩
  intro uIn huIn Ω r φ hs hd u left right F hlr hr0 hmap hdata V hV
  let S := regionI c Λ uIn
  let I := Icc left right
  let E := fun p => Real.log (Ω p)-Real.log (garfinkleOmega2 c p)
  let e := fun x => E (u,inverseOutgoingChart n x)
  let G := fun x => garfinklePhi c (u,-|x|^(2*(n : ℝ)))
  let T := |u|
  let W := |V|
  have hu0 : u < 0 := (hmap V hV).2.1
  let K := (4 : ℝ)^zC c*|Λ|^(1/c^2)
  have hK : 0 < K := by dsimp [K]; have := abs_pos.mpr hΛ.ne; positivity
  have hD : S ⊆ D0 := by
    change regionI c Λ uIn ⊆ D0
    rw [regionI_eq_regionK (by linarith [hcB.1])]
    exact regionK_subset_D0 hK
  have hΩ : ContDiffOn ℝ 3 Ω S :=
    (HS uIn ⟨by linarith [huIn.1,min_le_right UE US],huIn.2⟩ Ω r φ hs hd).1.of_le (by simp)
  have hpos : ∀ p ∈ S, 0 < Ω p := hs.2.2.2.2.2.1
  have hE := HE uIn ⟨by linarith [huIn.1,min_le_left UE US],huIn.2⟩ Ω r φ hs hd
    u left right hlr hr0 hmap V hV
  have hc1 : |c| ≤ 1 := abs_le.mpr ⟨by nlinarith [hcB.2.1],by nlinarith [hcB.2.1]⟩
  have hG := HG c hc1 u hu0 I (uniqueDiffOn_Icc hlr) (fun x hx => hx.2.trans_lt hr0) V hV
  have bound (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 3)
      (hE' : |iteratedDerivWithin j e I V| ≤ CE*(W^((n : ℝ)-(j : ℝ))*T^(-(1 : ℝ)/2)))
      (hG' : |iteratedDerivWithin j G I V| ≤ CG*W^((n : ℝ)-(j : ℝ))*T^(-(1 : ℝ)/2)) :
      |iteratedDerivWithin j F I V| ≤ (CE+2*CG)*(W^((n : ℝ)-(j : ℝ))*T^(-(1 : ℝ)/2)) := by
    have h := strip2G_lapseTraceCancellation (by omega : 1 ≤ n) hc hlr hr0 hD hΩ hpos hmap
      hdata (by omega : 1 ≤ j) (by omega : j ≤ 3) hV
    change iteratedDerivWithin j F I V = iteratedDerivWithin j e I V +
      (-2*c)*iteratedDerivWithin j G I V at h
    rw [h]
    have hcoef : |-2*c| ≤ 2 := by rw [abs_mul]; norm_num; linarith
    have H := (abs_add_le (iteratedDerivWithin j e I V) ((-2*c)*iteratedDerivWithin j G I V))
    rw [abs_mul] at H
    calc
      _ ≤ _ := H
      _ ≤ CE*(W^((n : ℝ)-(j : ℝ))*T^(-(1 : ℝ)/2)) +
          2*(CG*W^((n : ℝ)-(j : ℝ))*T^(-(1 : ℝ)/2)) := by
        exact add_le_add hE' (mul_le_mul hcoef hG' (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  exact ⟨by simpa using bound 1 (by simp) (by simpa using hE.1) (by simpa using hG.1),
    by simpa using bound 2 (by simp) (by simpa using hE.2.1) (by simpa using hG.2.1),
    by simpa using bound 3 (by simp) (by simpa using hE.2.2) (by simpa using hG.2.2)⟩

end CriticalCollapse.RrChainD
