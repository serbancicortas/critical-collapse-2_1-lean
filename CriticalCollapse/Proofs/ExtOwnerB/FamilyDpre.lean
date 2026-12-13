module

public import CriticalCollapse.Proofs.ExtOwnerB.FamilyEstimates
public import CriticalCollapse.Proofs.ExtOwnerB.FamilySystem
public import CriticalCollapse.Proofs.C3Fwd.SubrectangleCore
public import CriticalCollapse.Proofs.Pa236.LapseJets

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set P51x289

/-- Graph node P53G-DPRE and preliminary difference estimates
(P52-GAPS L190–204; source L2206–2215): all four actual D1–D3/DF
clauses on every closed bootstrap rectangle, including zero height.
All auxiliary estimates and matching jets are instantiated internally;
one coefficient precedes both auxiliary parameters and every rectangle. -/
theorem exteriorAuxiliaryFamily_dpre
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    let w := Elem.b0c n^2+1
    ∃ U V C : ℝ, 0 < U ∧ 0 < V ∧ 1 ≤ C ∧ U ≤ 1/2 ∧ V ≤ 1 ∧
      ∀ uIn T : ℝ, |uIn| ≤ U → uIn < 0 → 0 < T → T ≤ V →
      ∀ B : ExteriorBackground k n Λ κ C_H uIn,
      ∀ F : ExteriorAuxiliaryFamily B T,
      ∀ δ ε : ℝ, 0 < δ → δ < ε → ε < -uIn →
      ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 T,
      ∀ χ η₁ η₂ : ℝ, η₁ ≤ η₂ → η₂ ≤ w+η₁ →
      let D := exteriorAux uIn ε T
      let R := fun p => F.radius δ p-F.radius ε p
      let L := fun p => F.lapse δ p-F.lapse ε p
      (∀ u ∈ Icc a (-ε), ∀ W ∈ Icc 0 t, ∀ j ≤ k-1,
        |((partialV D)^[j+1] R) (u,W)| ≤ ε^χ*W*|u|^(((j:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[j] (fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p))) (u,W)| ≤
          ε^χ*W*|u|^((j:ℝ)*w+η₂)) →
      ∀ u ∈ Icc a (-ε), ∀ W ∈ Icc 0 t, ∀ i ≤ k-1,
        |((partialV D)^[i] R) (u,W)| ≤ C*ε^χ*W^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] L) (u,W)| ≤ C*ε^χ*W*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
        |Cm232.mixedV (Icc uIn (-ε)) D i R (u,W)| ≤
          C*ε^χ*W^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
        |((partialV D)^[i] (Cm232.differenceForcing D (F.radius δ) (F.radius ε) (F.scalar ε))) (u,W)| ≤
          C*ε^χ*W*|u|^(((i:ℝ)+1)*w+η₁-1) := by
  dsimp only
  let w := Elem.b0c n^2+1
  obtain ⟨Ap,Cs,Lt,Rt,UA,VA,hAp,hCs,_hLt,_hRt,hUA,hUA1,hVA,hVA1,hBounds⟩ :=
    exteriorAuxiliaryFamily_bounds n k hn hk Λ κ C_H hΛ hκ hCH
  let A := Ap+Cs
  have hA : 0 < A := by dsimp [A]; positivity
  have hApA : Ap ≤ A := by dsimp [A]; linarith
  have hCsA : Cs ≤ A := by dsimp [A]; linarith
  let A₀ := A+1
  have hA₀ : 1 ≤ A₀ := by dsimp [A₀]; linarith
  obtain ⟨L,hL,hLapse⟩ := Pa236.p52gPa_lapse_jets k A₀ hA₀
  let H := 1+2*A+C_H+L
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hAH : A ≤ H := by dsimp [H]; linarith
  have hLH : L ≤ H := by dsimp [H]; linarith
  have hACh : A+C_H ≤ H := by dsimp [H]; linarith
  obtain ⟨C,hC,hCore⟩ := C3Fwd.p53gDpre_on_source_subrectangle k Λ H hH
  let U := UA
  let V := VA
  refine ⟨U,V,C,hUA,hVA,hC,hUA1,hVA1,?_⟩
  intro uIn T huIn huIn0 hT hTV B F
  have hF := hBounds uIn
  have hAll (ρ : ℝ) (hρ : 0 < ρ) (hρin : ρ < -uIn) :=
    hF ρ T hρ hρin huIn hT hTV B F
  have huIn1 : |uIn| ≤ 1 := (huIn.trans hUA1).trans (by norm_num)
  have hT1 : T ≤ 1 := hTV.trans hVA1
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have u_props (ρ : ℝ) (hρ : 0 < ρ) (u : ℝ) (hu : u ∈ Icc uIn (-ρ)) :
      u < 0 ∧ 0 < |u| ∧ |u| ≤ 1 ∧ u ∈ Ico uIn 0 := by
    have hu0 : u < 0 := by linarith [hu.2]
    have hx1 : |u| ≤ 1 := by
      rw [abs_of_neg hu0]
      rw [abs_of_neg huIn0] at huIn1
      linarith [hu.1]
    exact ⟨hu0,abs_pos.mpr hu0.ne,hx1,hu.1,hu0⟩
  have bg_mixed (j : ℕ) (hj : j ≤ k-1) (u : ℝ) (hu : u ∈ Ico uIn 0) :
      partialU B.domain ((partialV B.domain)^[j] B.scalar) (u,0)=
        Cm232.mixedV (Ico uIn 0) B.domain j B.scalar (u,0) := by
    exact (P51x289.mixedV_eq_partialU_on_trace B.solution.2.1 (uniqueDiffOn_Ico uIn 0)
      j (B.solution.2.2.2.2.1.of_le (by exact_mod_cast (show j+1 ≤ k by omega))) hu B.cone).symm
  have bg_radius_mixed (j : ℕ) (hj : j ≤ k-1) (u : ℝ) (hu : u ∈ Ico uIn 0) :
      |partialU B.domain ((partialV B.domain)^[j] B.radius) (u,0)| ≤ C_H*|u|^((j:ℝ)*w) := by
    rw [← P51x289.mixedV_eq_partialU_on_trace B.solution.2.1 (uniqueDiffOn_Ico uIn 0)
      j (B.solution.2.2.2.1.of_le (by exact_mod_cast (show j+1 ≤ k+1 by omega))) hu B.cone]
    exact B.h9 u hu j (by omega)
  have scalar_bg (j : ℕ) (hj : j ≤ k-1) (u : ℝ) (hu : u ∈ Ico uIn 0) :
      |partialU B.domain ((partialV B.domain)^[j] B.scalar) (u,0)| ≤ C_H*|u|^((j:ℝ)*w-1) := by
    by_cases hj0 : j=0
    · subst j
      simpa only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_sub,Real.rpow_neg_one] using (B.h2 u hu).2
    · rw [bg_mixed j hj u hu]
      exact B.h4 u hu j (by omega) (by omega)
  have scales (ρ : ℝ) (hρ : 0 < ρ) (hρin : ρ < -uIn) :
      ∀ u ∈ Icc uIn (-ρ), ∀ W ∈ Icc 0 T,
      F.lapse ρ (u,W) ≤ H*|u|^(w-1) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
        |((partialV (exteriorAux uIn ρ T))^[j] (fun p => Real.log (F.lapse ρ p))) (u,W)| ≤ H*|u|^((j:ℝ)*w)) ∧
      (∀ j ≤ k-1, |((partialV (exteriorAux uIn ρ T))^[j] (F.lapse ρ)) (u,W)| ≤ H*|u|^((j:ℝ)*w+(w-1))) ∧
      |u|/4 ≤ F.radius ρ (u,W) ∧
      (∀ j ≤ k, |((partialV (exteriorAux uIn ρ T))^[j] (F.radius ρ)) (u,W)| ≤ H*|u|^((j:ℝ)*w+1)) ∧
      (∀ j ≤ k-1, |partialU (exteriorAux uIn ρ T) ((partialV (exteriorAux uIn ρ T))^[j] (F.radius ρ)) (u,W)| ≤ H*|u|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV (exteriorAux uIn ρ T))^[j] (F.scalar ρ)) (u,W)| ≤ H*|u|^((j:ℝ)*w)) ∧
      (∀ j ≤ k-1, |partialU (exteriorAux uIn ρ T) ((partialV (exteriorAux uIn ρ T))^[j] (F.scalar ρ)) (u,W)| ≤ H*|u|^((j:ℝ)*w-1)) := by
    intro u hu W hW
    have hx := (u_props ρ hρ u hu).2.1
    have hx1 := (u_props ρ hρ u hu).2.2.1
    have huBg := (u_props ρ hρ u hu).2.2.2
    have hp : (u,W) ∈ exteriorAux uIn ρ T := ⟨hu,hW⟩
    have hb := hAll ρ hρ hρin
    obtain ⟨hdVr,hr,hrlo,hrhi,hrr₀,hΩ,hlog₀,hur,hmixR₀⟩ := hb.1 (u,W) hp
    have hrange := And.intro hrlo hrhi
    have hΩhi := hΩ.2.trans (mul_le_mul_of_nonneg_right hApA (by positivity))
    have hlog := fun j hj (hjk : j ≤ k-1) => (hlog₀ j hj (by omega)).trans
      (mul_le_mul_of_nonneg_right hApA (by positivity))
    have hrr := fun j (hj : j ≤ k-1) => And.intro
      ((hrr₀ j (show j+1 ≤ k from by omega)).1.trans (mul_le_mul_of_nonneg_right hApA (by positivity)))
      ((hrr₀ j (show j+1 ≤ k from by omega)).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hApA hW.1) (by positivity)))
    have hmixR := fun j (hj : j ≤ k-1) => (hmixR₀ j (show j+1 ≤ k from by omega)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hApA hW.1) (by positivity))
    have hlow := fun j (hj : j ≤ k-1) => (hb.2.1 (u,W) hp j (show j+1 ≤ k from by omega)).1.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCsA hW.1) (by positivity))
    have hdu := fun j (hj : j ≤ k-1) => (hb.2.1 (u,W) hp j (show j+1 ≤ k from by omega)).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCsA hW.1) (by positivity))
    have htop := (hb.2.2.1 (u,W) hp).2.trans
      (mul_le_mul_of_nonneg_right hCsA (by positivity))
    have hs := F.solution ρ hρ hρin
    have lapseJets := hLapse (exteriorAux uIn ρ T) (F.lapse ρ) hs.2.1 hs.2.2.1 hs.2.2.2.2.2.1
      u T |u| w hT hx (fun v hv => ⟨hu,hv⟩)
      (fun v hv => (show F.lapse ρ (u,v) ≤ A*|u|^(w-1) by
        exact ((hAll ρ hρ hρin).1 (u,v) ⟨hu,hv⟩).2.2.2.2.2.1 |>.2.trans
          (mul_le_mul_of_nonneg_right hApA (by positivity))).trans (by
        gcongr
        have he := Real.one_le_exp (show (0:ℝ) ≤ 1 by norm_num)
        dsimp [A₀,A]; nlinarith))
      (fun j hj hjk v hv => (((hAll ρ hρ hρin).1 (u,v) ⟨hu,hv⟩).2.2.2.2.2.2.1 j hj (by omega)).trans (by
        gcongr; dsimp [A₀,A]; linarith))
    have absorb (p : ℝ) : A*W*|u|^(p+w) ≤ A*|u|^p := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (Pa236.p52gPa_weight_absorption hx hx1 hW.1 (hW.2.trans hT1) hw (A := p)) hA.le
    have combine (x y p : ℝ) (hxy : |x-y| ≤ A*W*|u|^(p+w)) (hy : |y| ≤ C_H*|u|^p) :
        |x| ≤ H*|u|^p := by
      calc
        _ ≤ |x-y|+|y| := by simpa only [sub_add_cancel] using abs_add_le (x-y) y
        _ ≤ A*|u|^p+C_H*|u|^p := add_le_add (hxy.trans (absorb p)) hy
        _ = (A+C_H)*|u|^p := by ring
        _ ≤ _ := by gcongr
    refine ⟨hΩhi.trans (by gcongr),?_,?_,hrange.1,?_,?_,?_,?_⟩
    · intro j hj hjk
      exact (hlog j hj hjk).trans (by gcongr)
    · intro j hj
      have hh := lapseJets j hj W hW
      have he : |u|^(w-1)*(|u|^w)^j=|u|^((j:ℝ)*w+(w-1)) := by
        rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx]
        congr 1; ring
      rw [mul_assoc,he] at hh
      exact hh.trans (by gcongr)
    · intro j hj
      by_cases hj0 : j=0
      · subst j
        simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add,Real.rpow_one]
        rw [abs_of_pos (F.radius_pos ρ hρ hρin (u,W) hp)]
        exact hrange.2.trans (by have hh := mul_le_mul_of_nonneg_right hH hx.le; nlinarith)
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hh := (hrr j (by omega)).1
        simp only [Nat.cast_succ] at hh ⊢
        exact hh.trans (by gcongr)
    · intro j hj
      apply combine _ _ ((j:ℝ)*w) _ (bg_radius_mixed j hj u huBg)
      have he : ((j:ℝ)+1)*(Elem.b0c n^2+1)=(j:ℝ)*w+w := by dsimp [w]; ring
      simpa only [he,mul_assoc] using hmixR j hj
    · intro j hj hjk
      by_cases hjtop : j=k
      · subst j
        exact htop.trans (by gcongr)
      · apply combine _ _ ((j:ℝ)*w) _ (B.h3 u huBg j hj hjk)
        have he : ((j:ℝ)+1)*(Elem.b0c n^2+1)=(j:ℝ)*w+w := by dsimp [w]; ring
        simpa only [he,mul_assoc] using hlow j (by omega)
    · intro j hj
      apply combine _ _ ((j:ℝ)*w-1) _ (scalar_bg j hj u huBg)
      have he : ((j:ℝ)+1)*(Elem.b0c n^2+1)-1=((j:ℝ)*w-1)+w := by dsimp [w]; ring
      simpa only [he,mul_assoc] using hdu j hj
  intro δ ε hδ hδε hεin a ha t ht χ η₁ η₂ hη₁₂ hη₂ hboot u hu W hW i hi
  let D := exteriorAux uIn ε T
  let Dδ := exteriorAux uIn δ T
  have hε : 0 < ε := hδ.trans hδε
  have hδin : δ < -uIn := hδε.trans hεin
  have hab : uIn < -ε := by linarith
  have habδ : uIn < -δ := by linarith
  have hsub : D ⊆ Dδ := prod_mono (Icc_subset_Icc le_rfl (by linarith)) Subset.rfl
  have hsδ := F.solution δ hδ hδin
  have hsε := F.solution ε hε hεin
  have hD := hsε.2.1
  have hsolδ := Model2.isDoubleNullSolution_mono hsδ hsub hD
  have hrest (f : ℝ × ℝ → ℝ) (N j : ℕ) (hf : ContDiffOn ℝ N f Dδ) (hj : j ≤ N) :
      EqOn ((partialV D)^[j] f) ((partialV Dδ)^[j] f) D :=
    P51x289.normal_subset hsub hD hsδ.2.1 j (hf.of_le (by exact_mod_cast hj))
  have hmrest (f : ℝ × ℝ → ℝ) (N j : ℕ) (hf : ContDiffOn ℝ N f Dδ) (hj : j+1 ≤ N) :
      EqOn (partialU D ((partialV D)^[j] f)) (partialU Dδ ((partialV Dδ)^[j] f)) D :=
    P51x289.mixed_subset hsub hD hsδ.2.1 j (hf.of_le (by exact_mod_cast hj))
  have hScδ := scales δ hδ hδin
  have hScε := scales ε hε hεin
  have hzero := fun v hv j (hj : j ≤ k) =>
    (ExtOwnerC.exteriorAuxiliaryFamily_differenceJets B F hδ hδε hεin hT v hv).2.1 j (by omega)
  have hAux : ∀ v ∈ Icc a (-ε), ∀ Z ∈ Icc 0 t,
      (F.lapse δ (v,Z) ≤ H*|v|^(w-1) ∧ F.lapse ε (v,Z) ≤ H*|v|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j+1 ≤ k →
        |((partialV D)^[j] (fun p => Real.log (F.lapse δ p))) (v,Z)| ≤ H*|v|^((j:ℝ)*w) ∧
        |((partialV D)^[j] (fun p => Real.log (F.lapse ε p))) (v,Z)| ≤ H*|v|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, j+1 ≤ k →
        |((partialV D)^[j] (F.lapse ε)) (v,Z)| ≤ H*|v|^((j:ℝ)*w+(w-1)) ∧
        |((partialV D)^[j] (F.radius δ)) (v,Z)| ≤ H*|v|^((j:ℝ)*w+1)) := by
    intro v hv Z hZ
    have hvε : v ∈ Icc uIn (-ε) := ⟨ha.1.trans hv.1,hv.2⟩
    have hvδ : v ∈ Icc uIn (-δ) := ⟨hvε.1,by linarith [hv.2]⟩
    have hZT : Z ∈ Icc 0 T := ⟨hZ.1,hZ.2.trans ht.2⟩
    have hd := hScδ v hvδ Z hZT
    have he := hScε v hvε Z hZT
    refine ⟨⟨hd.1,he.1⟩,?_,?_⟩
    · intro j hj hjk
      rw [hrest (fun p => Real.log (F.lapse δ p)) k j
        (hsδ.2.2.1.log (fun p hp => (hsδ.2.2.2.2.2.1 p hp).ne')) (by omega) ⟨hvε,hZT⟩]
      exact ⟨hd.2.1 j hj (by omega),he.2.1 j hj (by omega)⟩
    · intro j hj
      rw [hrest (F.radius δ) (k+1) j hsδ.2.2.2.1 (by omega) ⟨hvε,hZT⟩]
      exact ⟨he.2.2.1 j (by omega),hd.2.2.2.2.1 j (by omega)⟩
  have hOther : ∀ v ∈ Icc a (-ε), ∀ Z ∈ Icc 0 t,
      |v|/4 ≤ F.radius δ (v,Z) ∧ |v|/4 ≤ F.radius ε (v,Z) ∧
      (∀ j ≤ k,
        |((partialV D)^[j] (F.radius δ)) (v,Z)| ≤ H*|v|^((j:ℝ)*w+1) ∧
        |((partialV D)^[j] (F.radius ε)) (v,Z)| ≤ H*|v|^((j:ℝ)*w+1)) ∧
      (∀ j : ℕ, j+1 ≤ k →
        |partialU D ((partialV D)^[j] (F.radius δ)) (v,Z)| ≤ H*|v|^((j:ℝ)*w) ∧
        |partialU D ((partialV D)^[j] (F.radius ε)) (v,Z)| ≤ H*|v|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, j+1 ≤ k →
        |((partialV D)^[j+1] (F.scalar ε)) (v,Z)| ≤ H*|v|^(((j:ℝ)+1)*w) ∧
        |partialU D ((partialV D)^[j] (F.scalar ε)) (v,Z)| ≤ H*|v|^((j:ℝ)*w-1)) := by
    intro v hv Z hZ
    have hvε : v ∈ Icc uIn (-ε) := ⟨ha.1.trans hv.1,hv.2⟩
    have hvδ : v ∈ Icc uIn (-δ) := ⟨hvε.1,by linarith [hv.2]⟩
    have hZT : Z ∈ Icc 0 T := ⟨hZ.1,hZ.2.trans ht.2⟩
    have hd := hScδ v hvδ Z hZT
    have he := hScε v hvε Z hZT
    refine ⟨hd.2.2.2.1,he.2.2.2.1,?_,?_,?_⟩
    · intro j hj
      rw [hrest (F.radius δ) (k+1) j hsδ.2.2.2.1 (by omega) ⟨hvε,hZT⟩]
      exact ⟨hd.2.2.2.2.1 j hj,he.2.2.2.2.1 j hj⟩
    · intro j hj
      rw [hmrest (F.radius δ) (k+1) j hsδ.2.2.2.1 (by omega) ⟨hvε,hZT⟩]
      exact ⟨hd.2.2.2.2.2.1 j (by omega),he.2.2.2.2.2.1 j (by omega)⟩
    · intro j hj
      constructor
      · simpa only [Nat.cast_add,Nat.cast_one] using he.2.2.2.2.2.2.1 (j+1) (by omega) hj
      · exact he.2.2.2.2.2.2.2 j (by omega)
  exact hCore uIn ε T a t χ w η₁ η₂ hε hεin huIn1 hT hT1 ha ht.1 ht.2 hw hη₁₂ hη₂
    (F.lapse δ) (F.radius δ) (F.scalar δ) (F.lapse ε) (F.radius ε) (F.scalar ε)
    hsolδ hsε (fun p hp => F.radius_pos δ hδ hδin p (hsub hp))
    (F.radius_pos ε hε hεin) hzero hAux hOther
    (fun v hv Z hZ j hj => hboot v hv Z hZ j (by omega)) u hu W hW i (by omega)


end CriticalCollapse.ExtOwnerB
