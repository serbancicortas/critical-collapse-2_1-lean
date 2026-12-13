module

public import CriticalCollapse.Proofs.RiEps.FrameSourceWeight
public import CriticalCollapse.Proofs.RiEps.BondiFramePullback

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BCU ( §4): all ordered
actual Bondi frame derivatives through total order three share one
majorant, derived from the normalized source mixed jets and the two
radial radius rows. Pure and mixed higher null derivatives use finite
regularity of the constructed inverse chart. No frame estimate is an
input to this component; complete source-supplier instantiation remains. -/
theorem bondiFrame_from_sourceMajorant (B : ℝ) (hB : 0 ≤ B) :
    ∃ C ≥ 1, ∀ {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ},
      UniqueDiffOn ℝ D → IsCompact D →
      (∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected) →
      ContDiffOn ℝ 4 r D → ContDiffOn ℝ 3 f D →
      (∀ p ∈ D, 1/4 ≤ partialV D r p) →
      let chart := Gt36.bondiMap r
      let BE := chart '' D
      let inv := Function.invFunOn chart D
      let F := fun q => f (inv q)
      let bar := fun q => -2*partialU D r (inv q)
      let N := fun g q => BondiConv2.bondiN BE (bar q) g q
      ∀ p ∈ D, ∀ {U V X s : ℝ},
      0 < U → U ≤ 1 → 0 < V → 1 ≤ X → X = U/V →
      |partialV D (partialV D r) p| ≤ B/V →
      |partialV D (partialV D (partialV D r)) p| ≤ B/V^2 →
      |f p| ≤ B*U^(-3:ℝ)*X^(s+3) →
      (∀ a j : ℕ, a+j ≤ 3 → 0 < a+j →
        |((partialV D)^[a] ((partialU D)^[j] f)) p| ≤
          B*(U^(-(j:ℝ))*X^(s+(j:ℝ)))/V^a) →
      ∀ a j : ℕ, a+j ≤ 3 →
        |((partialV BE)^[a] (N^[j] F)) (chart p)| ≤ C*U^(-3:ℝ)*X^(s+3) := by
  let P2 := (16+64*B)*B
  let P3 := (64+1024*B+3072*B^2)*B
  let C := 1+B+4*B+P2+P3
  have hP2 : 0 ≤ P2 := by dsimp [P2]; positivity
  have hP3 : 0 ≤ P3 := by dsimp [P3]; positivity
  have hC : 1 ≤ C := by dsimp [C]; linarith only [hB,hP2,hP3]
  have hBC : B ≤ C := by dsimp [C]; linarith only [hB,hP2,hP3]
  have hC1 : 4*B ≤ C := by dsimp [C]; linarith only [hB,hP2,hP3]
  have hC2 : P2 ≤ C := by dsimp [C]; linarith only [hB,hP3]
  have hC3 : P3 ≤ C := by dsimp [C]; linarith only [hB,hP2]
  refine ⟨C,hC,?_⟩
  intro D r f hD hcompact hsections hr hf hP chart BE inv F bar N p hp
    U V X s hU hU1 hV hX hXV hh hj hz hsource
  have hPpos : ∀ q ∈ D, 0 < partialV D r q := by
    intro q hq
    linarith only [hP q hq]
  have hPne : ∀ q ∈ D, partialV D r q ≠ 0 := fun q hq => (hPpos q hq).ne'
  have hBE := bondiImage_uniqueDiffOn hD (hr.differentiableOn (by norm_num)) hPne
  have H := bondi_iterateN_on_compactImage hD hcompact hsections hr hf hPpos
  have hfinish {K : ℝ} (hK : 0 ≤ K) (hKC : K ≤ C) (a j : ℕ) (haj : a+j ≤ 3) :
      K*(U^(-(j:ℝ))*X^(s+(j:ℝ)))/V^a ≤ C*U^(-3:ℝ)*X^(s+3) := by
    calc
      _ = K*(U^(-(j:ℝ))*X^(s+(j:ℝ))/V^a) := by ring
      _ ≤ K*(U^(-3:ℝ)*X^(s+3)) := mul_le_mul_of_nonneg_left
        (bondiFrame_normalized_source_weight hU hU1 hV hX hXV a j haj) hK
      _ ≤ C*(U^(-3:ℝ)*X^(s+3)) := mul_le_mul_of_nonneg_right hKC (by positivity)
      _ = _ := by ring
  intro a j haj
  have ha : a ≤ 3 := by omega
  have hj3 : j ≤ 3 := by omega
  have hEq := (H j hj3).2
  interval_cases a
  · change |(N^[j] F) (chart p)| ≤ _
    have hep : (N^[j] F) (chart p) = ((partialU D)^[j] f) p := hEq hp
    rw [hep]
    by_cases hj0 : j = 0
    · subst j
      exact hz.trans (by gcongr)
    · have Hj := hsource 0 j haj (by omega)
      exact Hj.trans (hfinish hB hBC 0 j haj)
  · have hFn : ContDiffOn ℝ 1 (N^[j] F) BE :=
      (H j hj3).1.of_le (by exact_mod_cast (by omega : 1 ≤ 3-j))
    have he := (Gt36.gt36_conversion_identities hD hp
      (hr.differentiableOn (by norm_num) p hp)
      (hFn.differentiableOn (by norm_num) _ (mem_image_of_mem chart hp)) (hPne p hp)).1
    rw [partialV_congr hEq hp] at he
    change |partialV BE (N^[j] F) (chart p)| ≤ _
    rw [he]
    have hbcl := (bcl_algebra (h := (0:ℝ)) (j := (0:ℝ))
      (a := partialV D ((partialU D)^[j] f) p) (b := (0:ℝ)) (d := (0:ℝ)) (hP p hp)).1
    have Hs := hsource 1 j haj (by omega)
    have Hs' : |partialV D ((partialU D)^[j] f) p| ≤ B*(U^(-(j:ℝ))*X^(s+(j:ℝ)))/V := by
      simpa only [Function.iterate_one,pow_one] using Hs
    calc
      _ ≤ 4*|partialV D ((partialU D)^[j] f) p| := hbcl
      _ ≤ 4*(B*(U^(-(j:ℝ))*X^(s+(j:ℝ)))/V) := by gcongr
      _ = (4*B)*(U^(-(j:ℝ))*X^(s+(j:ℝ)))/V^1 := by ring
      _ ≤ _ := hfinish (by positivity) hC1 1 j haj
  · have hFn : ContDiffOn ℝ 2 (N^[j] F) BE :=
      (H j hj3).1.of_le (by exact_mod_cast (by omega : 2 ≤ 3-j))
    have hfn : ContDiffOn ℝ 2 ((partialU D)^[j] f) D :=
      contDiffOn_iterate_partialU hD j 2
        (hf.of_le (by exact_mod_cast (by omega : 2+j ≤ 3)))
    have he := bondiRadial_second_pullback hD hBE (hr.of_le (by norm_num))
      hfn hFn hEq hPne hp
    change |partialV BE (partialV BE (N^[j] F)) (chart p)| ≤ _
    rw [he]
    have H1 := hsource 1 j (by omega) (by omega)
    have H2 := hsource 2 j haj (by omega)
    have hbcl := (bcl_weighted_algebra
      (p := partialV D r p) (h := partialV D (partialV D r) p)
      (j := partialV D (partialV D (partialV D r)) p)
      (a := partialV D ((partialU D)^[j] f) p)
      (b := partialV D (partialV D ((partialU D)^[j] f)) p) (d := (0:ℝ))
      (R := B) (M := B) (w := U^(-(j:ℝ))*X^(s+(j:ℝ))) (V := V)
      (hP p hp) hV hB hB (by positivity) hh hj
      (by simpa only [Function.iterate_one,pow_one] using H1) H2
      (by rw [abs_zero]; positivity)).2.1
    exact hbcl.trans (hfinish hP2 hC2 2 j haj)
  · have hj0 : j = 0 := by omega
    subst j
    have hF : ContDiffOn ℝ 3 F BE := (H 0 (by norm_num)).1
    have he := bondiRadial_third_pullback hD hBE (hr.of_le (by norm_num))
      hf hF (H 0 (by norm_num)).2 hPne hp
    change |partialV BE (partialV BE (partialV BE F)) (chart p)| ≤ _
    rw [he]
    have H1 := hsource 1 0 (by norm_num) (by norm_num)
    have H2 := hsource 2 0 (by norm_num) (by norm_num)
    have H3 := hsource 3 0 (by norm_num) (by norm_num)
    have hbcl := (bcl_weighted_algebra
      (p := partialV D r p) (h := partialV D (partialV D r) p)
      (j := partialV D (partialV D (partialV D r)) p)
      (a := partialV D f p) (b := partialV D (partialV D f) p)
      (d := partialV D (partialV D (partialV D f)) p)
      (R := B) (M := B) (w := U^(-(0:ℝ))*X^(s+(0:ℝ))) (V := V)
      (hP p hp) hV hB hB (by positivity) hh hj
      (by simpa using H1) (by simpa using H2) (by simpa using H3)).2.2
    apply hbcl.trans
    simpa only [Nat.cast_zero] using hfinish hP3 hC3 3 0 (by norm_num)

end CriticalCollapse.RiEps
