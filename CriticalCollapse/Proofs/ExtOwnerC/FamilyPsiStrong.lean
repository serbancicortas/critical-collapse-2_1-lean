module

public import CriticalCollapse.Proofs.ExtOwnerC.PsiTransport
public import CriticalCollapse.Proofs.ExtOwnerC.FamilyBootstrap
public import CriticalCollapse.Proofs.ExtOwnerC.FamilyPreliminary
public import CriticalCollapse.Proofs.ExtOwnerA.RenormalizedRough
public import CriticalCollapse.Proofs.ExtOwnerA.LogRadius

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289 P5a288

/-- Graph node P53G-PSI (P52-GAPS L206–217), actual-family export:
the strong top-jet weight with all four source clauses follows from the
landed endpoint bootstrap closure (P51-P52-IMPROVE L154–171).
Both positive thresholds and the coefficient precede every domain and
family. No predecessor remains open. -/
theorem p53gPsi_strong (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ C U Vstar : ℝ, 0 < C ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a T : ℝ, |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    ∀ ε : ℝ, 0 < ε → ε < -a →
    let D := exteriorAux a ε T
    let w := Elem.b0c n^2+1
    let g := fun p => ((partialV D)^[k] (F.scalar ε)) p-((partialV B.domain)^[k] B.scalar) (p.1,0)
    (∀ p ∈ D, |g p| ≤ C*p.2*|p.1|^((k:ℝ)*w+w)) ∧
    (∀ p ∈ D,
      (2/Real.sqrt (F.radius ε p))*derivWithin
        (fun u => Real.sqrt (F.radius ε (u,p.2))*g (u,p.2)) (Icc a (-ε)) p.1 =
      2*derivWithin (fun u => g (u,p.2)) (Icc a (-ε)) p.1+
        (partialU D (F.radius ε) p/F.radius ε p)*g p) ∧
    (∀ V ∈ Icc 0 T, g (-ε,V) = 0) ∧
    (∀ p ∈ D, |p.1|/4 ≤ F.radius ε p) := by
  have hCH0 : 0 ≤ C_H := by linarith
  let w := Elem.b0c n^2+1
  have hw : 1 ≤ w := by dsimp [w]; nlinarith [sq_nonneg (Elem.b0c n)]
  obtain ⟨A,Up,hA,hUp,_hUp1,hpre⟩ := exteriorAuxiliaryFamily_preliminary_of_bootstrap
    n k hn hk Λ κ C_H hΛ hκ hCH
  let R := A+C_H+1
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hAR : A ≤ R := by dsimp [R]; linarith
  have hAHR : A+C_H ≤ R := by dsimp [R]; linarith
  obtain ⟨L,hL,hlog⟩ := ExtOwnerA.radius_log_coefficients_of_bounds k R hR
  obtain ⟨P,hP,hrough⟩ := ExtOwnerA.renormalized_rough_from_flux k w L C_H hk (by linarith) hL.le hCH0
  obtain ⟨Cw,hCw,hclosure⟩ := exteriorAuxiliaryFamily_bootstrapClosure n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨C,hC,htop⟩ := renormalized_top_of_bounds k w L P Cw hk hw hL.le hP.le hCw.le
  obtain ⟨hδ₁,hδ₁₂,hδ₂⟩ := Bt233.bootstrap_exponents n hn
  let δ₁ := 1+Elem.b0c n^2/3
  let δ₂ := 1+2*Elem.b0c n^2/3
  obtain ⟨Uc,Vstar,hUc,hUc1,hV,hV1,hclosed⟩ := hclosure δ₁ δ₂ hδ₁ hδ₁₂ hδ₂
  refine ⟨C,min Uc Up,Vstar,hC,lt_min hUc hUp,(min_le_left _ _).trans hUc1,hV,hV1,?_⟩
  intro a T haU hT hTV B F ε hε hεin
  dsimp only
  have ha : a < -ε := by linarith
  have ha1 : |a| ≤ 1 := (haU.trans ((min_le_left _ _).trans hUc1)).trans (by norm_num)
  have hT1 : T ≤ 1 := hTV.trans hV1
  let D := exteriorAux a ε T
  let c := fun j u => ((partialV B.domain)^[j] B.scalar) (u,0)
  let ψ := fun p => F.scalar ε p-Ren227.taylorVPart k c 0 p
  let g := fun p => ((partialV D)^[k] (F.scalar ε)) p-c k p.1
  have hs := F.solution ε hε hεin
  have hr := F.radius_pos ε hε hεin
  have hclosure' := hclosed a ε T hε hεin (haU.trans (min_le_left _ _)) hT hTV B F
  have hp := hpre a ε T Cw δ₁ δ₂ hε hεin (haU.trans (min_le_right _ _)) hT hT1
    hδ₁ hδ₁₂ hδ₂ B F hclosure'
  have hjets (u : ℝ) (hu : u ∈ Icc a (-ε)) (j : ℕ) (hj : j ≤ k) :
      ((partialV D)^[j] (F.scalar ε)) (u,0) = c j u :=
    (exteriorAuxiliaryFamily_normalJets B F hε hεin hT u hu).2.2 j hj
  have hIn : (Icc a (-ε)).Nontrivial := ⟨a,⟨le_rfl,ha.le⟩,-ε,⟨ha.le,le_rfl⟩,ha.ne⟩
  have hJn : (Icc 0 T).Nontrivial := ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have hc : ∀ j ≤ k, DifferentiableOn ℝ (c j) (Icc a (-ε)) := by
    intro j hj u hu
    have hh := Cm232.scalar_jet_differentiable_u ordConnected_Icc ordConnected_Icc hIn hJn hs hr
      hj (show (u,0) ∈ D from ⟨hu,le_rfl,hT.le⟩)
    exact hh.congr (fun s hs' => (hjets s hs' j hj).symm) (hjets u hu j hj).symm
  have hI : Icc a (-ε) ⊆ Ico a 0 := fun u hu => ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos hε)⟩
  have hdc : ∀ u ∈ Icc a (-ε), ∀ j ≤ k,
      |derivWithin (c j) (Icc a (-ε)) u| ≤ C_H*|u|^((j:ℝ)*w-1) := by
    intro u hu j hj
    have hu' := hI hu
    have hd : HasDerivWithinAt (c j) (Cm232.mixedV (Ico a 0) B.domain j B.scalar (u,0)) (Ico a 0) u := by
      by_cases hjk : j = k
      · subst j
        exact B.scalar_top u hu'
      · have hh := normalJet_hasDeriv_on_trace B.solution.2.1 B.solution.2.2.2.2.1
          (by omega : j+1 ≤ k) B.cone hu'
        have he := mixedV_eq_partialU_on_trace B.solution.2.1 (uniqueDiffOn_Ico a 0) j
          (B.solution.2.2.2.2.1.of_le (by exact_mod_cast (by omega : j+1 ≤ k))) hu' B.cone
        rwa [← he] at hh
    rw [(hd.mono hI).derivWithin (uniqueDiffOn_Icc ha u hu)]
    by_cases hj0 : j = 0
    · subst j
      rw [mixedV_eq_partialU_on_trace B.solution.2.1 (uniqueDiffOn_Ico a 0) 0
        (B.solution.2.2.2.2.1.of_le (by exact_mod_cast (by omega : 1 ≤ k))) hu' B.cone]
      simpa only [Nat.cast_zero,zero_mul,zero_sub,Real.rpow_neg_one,Function.iterate_zero_apply]
        using (B.h2 u hu').2
    · exact B.h4 u hu' j (by omega) hj
  have hedge : ∀ V ∈ Icc 0 T, F.scalar ε (-ε,V) = Ode.taylorPoly k (fun j => c j (-ε)) V := by
    intro V hV
    rw [F.outgoing_scalar ε hε hεin V hV]
    unfold Ode.taylorPoly
    apply Finset.sum_congr rfl
    intro j _hj
    dsimp only [c]
    ring
  have hrange : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      |u|/4 ≤ F.radius ε (u,V) ∧ F.radius ε (u,V) ≤ |u| := by
    intro u hu V hV
    exact ⟨(hp (u,V) ⟨hu,hV⟩).2.2.1,(hp (u,V) ⟨hu,hV⟩).2.2.2.1⟩
  have hn : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV D)^[j] (F.radius ε)) (u,V)| ≤ R*|u|^((j:ℝ)*w+1) := by
    intro u hu V hV j hj hjk
    have hh := ((hp (u,V) ⟨hu,hV⟩).2.2.2.2.1 (j-1) (by omega)).1
    have he : j-1+1 = j := by omega
    have he' : ((j-1:ℕ):ℝ)+1 = (j:ℝ) := by exact_mod_cast he
    rw [he,he'] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hAR (by positivity))
  have hm : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ j ≤ k-1,
      |partialU D ((partialV D)^[j] (F.radius ε)) (u,V)| ≤ R*|u|^((j:ℝ)*w) := by
    intro u hu V hV j hj
    have hh := (hp (u,V) ⟨hu,hV⟩).2.2.2.2.2.2.2.2.1 j (by omega)
    have hin := B.h9 u (hI hu) j (by omega)
    rw [mixedV_eq_partialU_on_trace B.solution.2.1 (uniqueDiffOn_Ico a 0) j
      (B.solution.2.2.2.1.of_le (by exact_mod_cast (by omega : j+1 ≤ k+1))) (hI hu) B.cone] at hin
    have hx : |u| ≤ 1 := by
      rw [abs_of_neg (hu.2.trans_lt (neg_neg_of_pos hε)),abs_of_neg (ha.trans (neg_neg_of_pos hε))] at *
      linarith [hu.1]
    have hpow : |u|^(((j:ℝ)+1)*w) ≤ |u|^((j:ℝ)*w) :=
      Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (hu.2.trans_lt (neg_neg_of_pos hε)).ne) hx (by linarith)
    have htri := abs_add_le (partialU D ((partialV D)^[j] (F.radius ε)) (u,V)-
      partialU B.domain ((partialV B.domain)^[j] B.radius) (u,0))
      (partialU B.domain ((partialV B.domain)^[j] B.radius) (u,0))
    rw [sub_add_cancel] at htri
    have hinc : A*V*|u|^(((j:ℝ)+1)*w) ≤ A*|u|^((j:ℝ)*w) :=
      (mul_le_mul_of_nonneg_left hpow (mul_nonneg hA.le hV.1)).trans
        (by nlinarith [mul_le_mul_of_nonneg_right (hV.2.trans hT1) (show 0 ≤ A*|u|^((j:ℝ)*w) by positivity)])
    exact (htri.trans (add_le_add hh hin)).trans (by
      have hh' := mul_le_mul_of_nonneg_right hAHR (show 0 ≤ |u|^((j:ℝ)*w) by positivity)
      linarith)
  have hlogs := hlog a (-ε) T w (F.radius ε) ha (neg_neg_of_pos hε) hT hs.2.2.2.1 hrange hn hm
  have hrep : Ren227.renormalizedScalarField k B.domain B.scalar (F.scalar ε) = ψ := by
    funext p
    dsimp only [ψ]
    rw [Ren227.taylorVPart_eq]
    rfl
  have hflux : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      (∫ t in 0..V, (((partialV D)^[i+1] ψ) (u,t))^2) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) := by
    intro u hu V hV i hi
    have hh := (hclosure'.2.1 u hu V hV i (by omega)).2.2.2
    rw [hrep] at hh
    have hbulk : 0 ≤ ∫ s in u..(-ε), ∫ t in 0..V,
        |s|⁻¹*(((partialV D)^[i+1] ψ) (s,t))^2 := by
      apply intervalIntegral.integral_nonneg hu.2
      intro s _hs
      exact intervalIntegral.integral_nonneg hV.1 (fun t _ht => by positivity)
    exact (le_add_of_nonneg_right hbulk).trans hh
  have hrough' := hrough a (-ε) T Λ (F.lapse ε) (F.radius ε) (F.scalar ε) c
    ha (neg_neg_of_pos hε) ha1 hT hT1 hs hr
    (fun u hu V hV => ⟨(hlogs u hu V hV).2,(hlogs u hu V hV).1⟩)
    hc (fun u hu j hj hjk => B.h3 u (hI hu) j hj hjk) hdc hjets hflux
  have hfull := htop a (-ε) T Λ w (F.lapse ε) (F.radius ε) (F.scalar ε) c
    ha (neg_neg_of_pos hε) ha1 hT hw le_rfl hs
    (fun p hp => hrange p.1 hp.1 p.2 hp.2) hc hjets hedge
    (fun p hp => hlogs p.1 hp.1 p.2 hp.2)
    (fun p hp j hj hjk => hrough'.1 p.1 hp.1 p.2 hp.2 j hj hjk)
    (fun p hp j hj => hrough'.2 p.1 hp.1 p.2 hp.2 j hj)
    (by
      intro p hpd
      have hh := (hclosure'.2.2 p.1 hpd.1 p.2 hpd.2 (k-1) (by omega)).2.2.2.2
      rw [hrep] at hh
      have he : ((k-1:ℕ):ℝ)+2 = (k:ℝ)+1 := by
        have he' : ((k-1:ℕ):ℝ)+1 = (k:ℝ) := by exact_mod_cast (show k-1+1 = k by omega)
        linarith
      have hex : ((k:ℝ)+1)*w-1 = (k:ℝ)*w+w-1 := by ring
      simpa only [he,hex,w,ψ,D,exteriorAux] using hh)
  have heq : EqOn ((partialV D)^[k] ψ) g D := by
    intro p hpd
    rw [Ren227.iterate_partialV_sub_taylor (fun q hq => ⟨hq.1,mem_univ _⟩)
      hs.2.1 hs.2.2.2.2.1 c hc le_rfl hpd]
    dsimp only
    rw [Cm232.taylorVPart_shifted k c le_rfl]
    simp [g,D]
  change (∀ p ∈ D, |g p| ≤ C*p.2*|p.1|^((k:ℝ)*w+w)) ∧
    (∀ p ∈ D, (2/Real.sqrt (F.radius ε p))*derivWithin
      (fun u => Real.sqrt (F.radius ε (u,p.2))*g (u,p.2)) (Icc a (-ε)) p.1 =
      2*derivWithin (fun u => g (u,p.2)) (Icc a (-ε)) p.1+
        (partialU D (F.radius ε) p/F.radius ε p)*g p) ∧
      (∀ V ∈ Icc 0 T, g (-ε,V) = 0) ∧ (∀ p ∈ D, |p.1|/4 ≤ F.radius ε p)
  refine ⟨fun p hp => by rw [← heq hp]; exact hfull.1 p hp,?_,?_,hfull.2.2.2⟩
  · intro p hp
    have heqs : EqOn (fun u => ((partialV D)^[k] ψ) (u,p.2)) (fun u => g (u,p.2)) (Icc a (-ε)) :=
      fun u hu => heq ⟨hu,hp.2⟩
    have heqm : EqOn (fun u => Real.sqrt (F.radius ε (u,p.2))*((partialV D)^[k] ψ) (u,p.2))
      (fun u => Real.sqrt (F.radius ε (u,p.2))*g (u,p.2)) (Icc a (-ε)) :=
      fun u hu => congrArg (fun x => Real.sqrt (F.radius ε (u,p.2))*x) (heqs hu)
    have hh := hfull.2.1 p hp
    change (2/Real.sqrt (F.radius ε p))*derivWithin
      (fun u => Real.sqrt (F.radius ε (u,p.2))*((partialV D)^[k] ψ) (u,p.2)) (Icc a (-ε)) p.1 =
      2*Cm232.mixedV (Icc a (-ε)) D k ψ p+
        (partialU D (F.radius ε) p/F.radius ε p)*((partialV D)^[k] ψ) p at hh
    rw [derivWithin_congr heqm (heqm hp.1),heq hp] at hh
    dsimp only [Cm232.mixedV] at hh
    rwa [derivWithin_congr heqs (heqs hp.1)] at hh
  · intro V hV
    rw [← heq (show (-ε,V) ∈ D from ⟨⟨ha.le,le_rfl⟩,hV⟩)]
    exact hfull.2.2.1 V hV

end CriticalCollapse.ExtOwnerC
