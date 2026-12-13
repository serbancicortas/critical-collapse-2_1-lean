module

public import CriticalCollapse.Proofs.BnChainC.Seam
public import CriticalCollapse.Proofs.Bnc04b.RadiusJets
public import CriticalCollapse.Proofs.GtCore148.HigherWords

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Bnc04b GGGou2

/-- Graph node BNC09-10, initial jets:
classical regularity on an actual rectangle crossing the seam near
the corner gives agreement of the one-sided initial jets. All
derivatives are transferred through uniquely differentiable closed
rectangles; no matching normal derivative is assumed. -/
theorem bnc0910_initial_jets_of_neighbourhood
    {a b t α β σ : ℝ} {n : ℕ} {f : ℝ × ℝ → ℝ}
    (hab : a < b) (hat : a ≤ t) (htb : t < b)
    (hσ : 0 < σ) (hασ : α < -σ) (hσβ : σ < β)
    (hL : ContDiffOn ℝ n f (Icc a b ×ˢ Ioc α 0))
    (hR : ContDiffOn ℝ n f (Icc a b ×ˢ Ico 0 β))
    (hN : ContDiffOn ℝ n f (Icc t b ×ˢ Icc (-σ) σ)) :
    ∀ j ≤ n,
      ((partialV (Icc a b ×ˢ Ioc α 0))^[j] f) (b,0) =
      ((partialV (Icc a b ×ˢ Ico 0 β))^[j] f) (b,0) := by
  let DL := Icc a b ×ˢ Ioc α 0
  let DR := Icc a b ×ˢ Ico 0 β
  let N := Icc t b ×ˢ Icc (-σ) σ
  let QL := Icc t b ×ˢ Icc (-σ) 0
  let QR := Icc t b ×ˢ Icc 0 σ
  have hu := uniqueDiffOn_Icc hab
  have hDL : UniqueDiffOn ℝ DL := hu.prod (uniqueDiffOn_Ioc α 0)
  have hDR : UniqueDiffOn ℝ DR := hu.prod (uniqueDiffOn_Ico 0 β)
  have hN' : UniqueDiffOn ℝ N :=
    (uniqueDiffOn_Icc htb).prod (uniqueDiffOn_Icc (by linarith))
  have hQL : UniqueDiffOn ℝ QL :=
    (uniqueDiffOn_Icc htb).prod (uniqueDiffOn_Icc (by linarith))
  have hQR : UniqueDiffOn ℝ QR :=
    (uniqueDiffOn_Icc htb).prod (uniqueDiffOn_Icc hσ)
  have hQLL : QL ⊆ DL := fun p hp =>
    ⟨⟨hat.trans hp.1.1,hp.1.2⟩,⟨hασ.trans_le hp.2.1,hp.2.2⟩⟩
  have hQRR : QR ⊆ DR := fun p hp =>
    ⟨⟨hat.trans hp.1.1,hp.1.2⟩,⟨hp.2.1,hp.2.2.trans_lt hσβ⟩⟩
  have hQLN : QL ⊆ N := fun p hp => ⟨hp.1,⟨hp.2.1,hp.2.2.trans hσ.le⟩⟩
  have hQRN : QR ⊆ N := fun p hp => ⟨hp.1,⟨(by linarith [hp.2.1]),hp.2.2⟩⟩
  have hpL : (b,0) ∈ QL := ⟨⟨htb.le,le_rfl⟩,⟨by linarith,le_rfl⟩⟩
  have hpR : (b,0) ∈ QR := ⟨⟨htb.le,le_rfl⟩,⟨le_rfl,hσ.le⟩⟩
  have words (D : Set (ℝ × ℝ)) (j : ℕ) :
      wordPartial D (List.replicate j false) f = (partialV D)^[j] f := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [List.replicate_succ,wordPartial,ih,Function.iterate_succ_apply']
  intro j hj
  let w := List.replicate j false
  have hj' : (w.length : WithTop ℕ∞) ≤ n := by
    simpa [w] using (show (j : WithTop ℕ∞) ≤ n by exact_mod_cast hj)
  have hLL := GtCore148.gt22_words_subset hQLL hQL hDL w (hL.of_le hj') hpL
  have hLN := GtCore148.gt22_words_subset hQLN hQL hN' w (hN.of_le hj') hpL
  have hRR := GtCore148.gt22_words_subset hQRR hQR hDR w (hR.of_le hj') hpR
  have hRN := GtCore148.gt22_words_subset hQRN hQR hN' w (hN.of_le hj') hpR
  simpa only [w,words] using hLL.symm.trans (hLN.trans (hRN.symm.trans hRR))

/-- Graph node BNC09-10, full transport and pasting on a truncated
ray: the two actual one-sided solutions and a
classical corner neighbourhood give C3 scalar/lapse and C4 radius
across the whole ray, including its incoming endpoint. The landed
constraint/transport induction derives every jump equation and every
normal-jet agreement. The seam has been translated to zero. -/
theorem bnc0910_of_corner_neighbourhood
    {Λ a b t α β σ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hat : a ≤ t) (htb : t < b)
    (hσ : 0 < σ) (hασ : α < -σ) (hσβ : σ < β)
    (hL : IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Ioc α 0) Ω r φ)
    (hR : IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Ico 0 β) Ω r φ)
    (hrL : ∀ p ∈ Icc a b ×ˢ Ioc α 0, 0 < r p)
    (hrR : ∀ p ∈ Icc a b ×ˢ Ico 0 β, 0 < r p)
    (hΩN : ContDiffOn ℝ 3 Ω (Icc t b ×ˢ Icc (-σ) σ))
    (hrN : ContDiffOn ℝ 4 r (Icc t b ×ˢ Icc (-σ) σ))
    (hφN : ContDiffOn ℝ 3 φ (Icc t b ×ˢ Icc (-σ) σ))
    (hΩposN : ∀ p ∈ Icc t b ×ˢ Icc (-σ) σ, 0 < Ω p) :
    ContDiffOn ℝ 3 φ (Icc a b ×ˢ Ioo α β) ∧
      ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) (Icc a b ×ˢ Ioo α β) ∧
      ContDiffOn ℝ 4 r (Icc a b ×ˢ Ioo α β) ∧
      ContDiffOn ℝ 3 Ω (Icc a b ×ˢ Ioo α β) := by
  have hα : α < 0 := by linarith
  have hβ : 0 < β := by linarith
  have hJ : (Ioc α (0:ℝ)).Nontrivial :=
    ⟨α/2,⟨by linarith,by linarith⟩,0,⟨hα,le_rfl⟩,by linarith⟩
  have hK : (Ico (0:ℝ) β).Nontrivial :=
    ⟨0,⟨le_rfl,hβ⟩,β/2,⟨by linarith,by linarith⟩,by linarith⟩
  let N : AuxiliaryJetInterface 3 Λ := {
    a := a, b := b, x0 := 0, J := Ioc α 0, K := Ico 0 β,
    ab := hab, ordJ := ordConnected_Ioc, ordK := ordConnected_Ico,
    nontrivJ := hJ, nontrivK := hK, memJ := ⟨hα,le_rfl⟩, memK := ⟨le_rfl,hβ⟩,
    left := ⟨Ω,r,φ,hL,hrL⟩, right := ⟨Ω,r,φ,hR,hrR⟩,
    lapse := fun _ _ => rfl, radius := fun _ _ => rfl, scalar := fun _ _ => rfl }
  have cωL := hL.2.2.1.log (fun p hp => (hL.2.2.2.2.2.1 p hp).ne')
  have cωR := hR.2.2.1.log (fun p hp => (hR.2.2.2.2.2.1 p hp).ne')
  have cωN := hΩN.log (fun p hp => (hΩposN p hp).ne')
  have initφ := bnc0910_initial_jets_of_neighbourhood hab hat htb hσ hασ hσβ
    hL.2.2.2.2.1 hR.2.2.2.2.1 hφN
  have initω := bnc0910_initial_jets_of_neighbourhood hab hat htb hσ hασ hσβ cωL cωR cωN
  have initr := bnc0910_initial_jets_of_neighbourhood hab hat htb hσ hασ hσβ
    hL.2.2.2.1 hR.2.2.2.1 hrN
  have jets := auxiliaryVanishingJets_transport_of_initial N initφ initω (initr 1 (by norm_num))
  have hI : (Icc a b).Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  obtain ⟨cφ,cω,cr,_⟩ := bnc0910_paste ordConnected_Icc hI
    hL.2.2.2.2.1 hR.2.2.2.2.1 cωL cωR hL.2.2.2.1 hR.2.2.2.1
    (fun j hj u hu => (jets u hu).2.2 j hj)
    (fun j hj u hu => (jets u hu).2.1 j hj)
    (fun j hj u hu => (jets u hu).1 j hj)
  have cΩ := Calc.b0Paste_contDiffOn ordConnected_Icc hI 3 hL.2.2.1 hR.2.2.1
    (fun j hj u hu => N.lapse_from_log le_rfl hu (fun i hi => (jets u hu).2.1 i hi) j hj)
  exact ⟨cφ,cω,cr,cΩ⟩

end CriticalCollapse.BnChainC
