module

public import CriticalCollapse.Proofs.B05274.ScalarBound
public import CriticalCollapse.Proofs.B05274.LapseBound
public import CriticalCollapse.Proofs.Znorm186.JetNorm

@[expose] public section
namespace CriticalCollapse.B05274
open Set Bnc04b Bnc04c Bnc04d Bnc04e B03265 GGGou2 GtCore148 GtCt14

/-- Graph node BNC09-05, analytic assembly:
choose the third-order constant from the edge and lower norms, and choose
the geometric width before the fields. This intermediate theorem exposes
only the source data bounds and the lower estimates to be supplied by
BNC09-01S/03. Its conclusion states the three field norms directly. -/
theorem bnc0905_corner_apriori (Λ B E : ℝ) (hB : 0 ≤ B) (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 0 < H → ∃ δ : ℝ, 0 < δ ∧ δ ≤ H ∧
      ∀ η : ℝ, 0 < η → η ≤ δ → ∀ (c : ℝ) (Ω r φ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 3 Λ (bncQuadrant c H) Ω r φ →
      r (c,c)=0 → partialU (bncQuadrant c H) r (c,c)=-(1/2:ℝ) →
      partialV (bncQuadrant c H) r (c,c)=(1/2:ℝ) →
      Inv.fieldCkNorm 3 (bncQuadrant c H) r ≤ B →
      Inv.fieldCkNorm 2 (bncQuadrant c H) φ ≤ B →
      Inv.fieldCkNorm 2 (bncQuadrant c H) (fun p => Real.log (Ω p)) ≤ B →
      (∀ p ∈ bncQuadrant c H, Ω p ≤ B) →
      (∀ u ∈ Icc (c-H) c, ∀ w : List Bool, w.length ≤ 3 →
        |wordPartial (bncQuadrant c H) w φ (u,c)| ≤ E ∧
        |wordPartial (bncQuadrant c H) w (fun p => Real.log (Ω p)) (u,c)| ≤ E) →
      (∀ v ∈ Icc c (c+H),
        |partialV (bncQuadrant c H) (partialV (bncQuadrant c H)
          (partialV (bncQuadrant c H) φ)) (c,v)| ≤ E ∧
        |partialV (bncQuadrant c H) (partialV (bncQuadrant c H)
          (partialV (bncQuadrant c H) (fun p => Real.log (Ω p)))) (c,v)| ≤ E) →
      Inv.fieldCkNorm 3 (bncQuadrant c η) φ+
        Inv.fieldCkNorm 3 (bncQuadrant c η) (fun p => Real.log (Ω p))+
        Inv.fieldCkNorm 4 (bncQuadrant c η) r ≤ C := by
  let θ : ℝ := 27/1000
  let S := (4+17*cornerScale θ+20*(cornerScale θ)^2+50*(cornerScale θ)^3)*
    (E+(((1+θ)/2)/((1-θ)/2))*(1/((1-θ)/2))*(8*B^2))
  let T := max B (max E S)
  have hT : 0 ≤ T := hB.trans (le_max_left _ _)
  obtain ⟨W,hW,hLapse⟩ := bnc0905_lapse_words_uniform Λ B T E hB hT hE
  let A := max B (max T W)
  let R := max A (4*A*A+16*A*A*A)
  have hA : 0 ≤ A := hB.trans (le_max_left _ _)
  have hR : 0 ≤ R := hA.trans (le_max_left _ _)
  refine ⟨T+W+R,by positivity,?_⟩
  intro H hH
  obtain ⟨δ,hδ,hδH,hGeom⟩ := bnc0905_uniform_geometry B H hB hH
  refine ⟨min δ 1,lt_min hδ (by norm_num),
    (min_le_left _ _).trans hδH,?_⟩
  intro η hη hηδ c Ω r φ hs hr0 hU hV nr nf nw hΩ he hi
  have hηH : η ≤ H := (hηδ.trans (min_le_left _ _)).trans hδH
  let D := bncQuadrant c η
  let D0 := bncQuadrant c H
  have sub : D ⊆ D0 := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1],hp.1.2⟩,⟨hp.2.1,by linarith [hp.2.2]⟩⟩
  have hD := (bnc0905_closed_calculus c hη).1
  have hcl := (bnc0905_closed_calculus c hη).2
  have hD0 := (bnc0905_closed_calculus c hH).1
  have hcl0 := (bnc0905_closed_calculus c hH).2
  have hr3 : ContDiffOn ℝ 3 r D0 := hs.2.2.2.1.of_le (by norm_num)
  have cp : ContDiffOn ℝ 3 φ D0 := hs.2.2.2.2.1
  have cw : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) D0 :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have sol := Model2.isDoubleNullSolution_mono hs sub hD
  have g := hGeom η hη (hηδ.trans (min_le_left _ _)) c r hr3 hr0 hU hV nr
  have restrict (n : ℕ) {f : ℝ × ℝ → ℝ} (cf : ContDiffOn ℝ n f D0)
      (w : List Bool) (hw : w.length ≤ n) : EqOn (wordPartial D w f) (wordPartial D0 w f) D :=
    gt22_words_subset sub hD hD0 w (cf.of_le (by exact_mod_cast hw))
  have low {n : ℕ} {f : ℝ × ℝ → ℝ} (cf : ContDiffOn ℝ n f D0)
      (hn : Inv.fieldCkNorm n D0 f ≤ B) :
      ∀ p ∈ D, ∀ w : List Bool, w.length ≤ n → |wordPartial D w f p| ≤ B := by
    intro p hp w hw
    rw [restrict n cf w hw hp]
    exact (bnc0903_word_le_ckNorm (bnc0904_closed_calculus c hH).2 hD0 hcl0 cf w hw (sub hp)).trans hn
  have out : ∀ u ∈ Icc (c-η) c, ∀ w : List Bool, w.length ≤ 3 →
      |wordPartial D w φ (u,c)| ≤ E ∧
      |wordPartial D w (fun p => Real.log (Ω p)) (u,c)| ≤ E := by
    intro u hu w hw
    have hp : (u,c) ∈ D := ⟨hu,le_rfl,by linarith⟩
    rw [restrict 3 cp w hw hp,restrict 3 cw w hw hp]
    exact he u ⟨by linarith [hu.1],hu.2⟩ w hw
  have inc : ∀ v ∈ Icc c (c+η),
      |partialV D (partialV D (partialV D φ)) (c,v)| ≤ E ∧
      |partialV D (partialV D (partialV D (fun p => Real.log (Ω p)))) (c,v)| ≤ E := by
    intro v hv
    have hp : (c,v) ∈ D := ⟨⟨by linarith,le_rfl⟩,hv⟩
    have e1 := restrict 3 cp [false,false,false] (by decide) hp
    have e2 := restrict 3 cw [false,false,false] (by decide) hp
    change partialV D (partialV D (partialV D φ)) (c,v) = _ at e1
    change partialV D (partialV D (partialV D (fun p => Real.log (Ω p)))) (c,v) = _ at e2
    rw [e1,e2]
    exact hi v ⟨hv.1,by linarith [hv.2]⟩
  have jt : ‖actualBorelJet hη (cp.mono sub)‖ ≤ S :=
    bnc0905_scalar_transport_bound hη g (cp.mono sub) hB hE (low hr3 nr)
      (low (cp.of_le (by norm_num)) nf) (fun u hu w hw => (out u hu w hw).1)
      (fun v hv => (inc v hv).1)
      (fun p hp => by
        have hw := (sol.2.2.2.2.2.2 p hp.1).1
        dsimp [D] at hw
        linarith only [hw])
      bnc0905_theta0.1 le_rfl bnc0905_theta0.2.1 bnc0905_theta0.2.2
  have closed := bnc0905_scalar_closed_bound hη (cp.mono sub)
    (jt.trans (le_max_right E S)) (le_max_left E S) (fun u hu w hw => (out u hu w hw).1)
  have fp : ∀ w : List Bool, w.length ≤ 3 → ∀ p ∈ D, |wordPartial D w φ p| ≤ T :=
    bnc0905_third_words (bnc0904_closed_calculus c hη).2 hD hcl (cp.mono sub) hB
      (low (cp.of_le (by norm_num)) nf) closed
  have wp := hLapse c η hη (hηδ.trans (min_le_right _ _)) Ω r φ sol
    (fun p hp => hΩ p (sub hp)) (fun w hw p hp => low (cw.of_le (by norm_num)) nw p hp w hw)
    fp (fun u hu => (out u hu [true,true,true] (by decide)).2) (fun v hv => (inc v hv).2)
  have rp := bnc0905_fourth_radius_words sol hcl hA
    (gt22_jetDist_of_words 3 (fun w hw p hp => (low hr3 nr p hp w hw).trans (le_max_left B (max T W))))
    ((gt22_jetDist_of_words 3 wp).mono ((le_max_right T W).trans (le_max_right B (max T W))))
    ((gt22_jetDist_of_words 3 fp).mono ((le_max_left T W).trans (le_max_right B (max T W))))
  have fn := Znorm186.fieldCkNorm_le_of_jetDist hD (cp.mono sub) hT (gt22_jetDist_of_words 3 fp)
  have wn := Znorm186.fieldCkNorm_le_of_jetDist hD (cw.mono sub) hW (gt22_jetDist_of_words 3 wp)
  have rn := Znorm186.fieldCkNorm_le_of_jetDist hD sol.2.2.2.1 hR (gt22_jetDist_of_words 4 rp)
  exact add_le_add (add_le_add fn wn) rn

end CriticalCollapse.B05274
