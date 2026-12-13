module

public import CriticalCollapse.Proofs.RiEps.ScalarZeroth
public import CriticalCollapse.Proofs.RiEps.GeometricScales
public import CriticalCollapse.Proofs.RiEps.BondiCompactCubic

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3, BC3-in): the actual
initial-cone scalar and all three radial derivatives have one constant
chosen before epsilon and the fields. The lower-v endpoint follows from
the uniform separating curve; the scalar value follows from full centre
data. No slice majorants, scalar-value estimate, or continuity of a
family in epsilon is assumed. This component awaits instantiation of
the displayed numerical rows from the complete intrinsic suppliers. -/
theorem rieBC3_initialCone_from_intrinsicRows {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) (B : ℝ) (hB : 0 ≤ B)
    (uIn : ℝ) (huIn : uIn < 0) (huIn1 : -1 ≤ uIn) :
    ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ eps ∈ Ioc (0:ℝ) (1/16),
      let D := NCData.regionIEps uIn (Elem.uEps eps) c Lambda eps
      ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Lambda D O r phi →
      HasCenterData D (phiCenterLog (NCData.cEps c eps)) O r phi →
      (∀ q ∈ D, 1/4 ≤ partialV D r q) →
      (∀ q ∈ D,
        |partialV D phi q| ≤ B*(|q.1|^(-(1:ℝ)/2)*|q.2|^(-(1:ℝ)/2)) ∧
        |partialV D (partialV D phi) q| ≤ B*(|q.1|^(-(1:ℝ)/2)*|q.2|^(-(3:ℝ)/2)) ∧
        |partialV D (partialV D (partialV D phi)) q| ≤
          B*(|q.1|^(-(1:ℝ)/2)*|q.2|^(-(5:ℝ)/2)) ∧
        |partialV D (partialV D r) q| ≤ B/|q.2| ∧
        |partialV D (partialV D (partialV D r)) q| ≤ B/|q.2|^2) →
      let chart := Gt36.bondiMap r
      let BE := chart '' D
      let F := fun q => phi (Function.invFunOn chart D q)
      ∀ v : ℝ, (uIn,v) ∈ D →
        |F (chart (uIn,v))| ≤ C ∧
        |partialV BE F (chart (uIn,v))| ≤ C ∧
        |partialV BE (partialV BE F) (chart (uIn,v))| ≤ C ∧
        |partialV BE (partialV BE (partialV BE F)) (chart (uIn,v))| ≤ C := by
  let s : ℝ := (2*(n:ℝ)-1)/(2*(n:ℝ))
  let U := |uIn|
  have hU : 0 < U := abs_pos.mpr huIn.ne
  have hU1 : U ≤ 1 := by dsimp [U]; rw [abs_of_neg huIn]; linarith only [huIn1]
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith only [hn4]
  have hs0 : 0 < s := div_pos (by linarith only [hn4]) (by positivity)
  have hs1 : s < 1 := (div_lt_one (by positivity)).2 (by linarith only [])
  obtain ⟨K,hK,Khi,_hKhi,Hcoef⟩ := epsilonCurveCoefficient_bounds hn hLambda
  let d := K*U^(s+2)
  have hd : 0 < d := by dsimp [d]; positivity
  let M := B*U^(-(1:ℝ)/2)*(d^(-(1:ℝ)/2)+d^(-(3:ℝ)/2)+d^(-(5:ℝ)/2))
  let N := B/d+B/d^2
  let C0 := |Real.log U|+2*B
  let C := 1+C0+4*M+(16+64*N)*M+(64+1024*N+3072*N^2)*M
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
  have hA1 : 0 ≤ 4*M := by positivity
  have hA2 : 0 ≤ (16+64*N)*M := by positivity
  have hA3 : 0 ≤ (64+1024*N+3072*N^2)*M := by positivity
  have hCM0 : C0 ≤ C := by dsimp [C]; linarith only [hA1,hA2,hA3]
  have hCM1 : 4*M ≤ C := by dsimp [C]; linarith only [hC0,hA2,hA3]
  have hCM2 : (16+64*N)*M ≤ C := by dsimp [C]; linarith only [hC0,hA1,hA3]
  have hCM3 : (64+1024*N+3072*N^2)*M ≤ C := by dsimp [C]; linarith only [hC0,hA1,hA2]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro c hc eps heps D O r phi hs hdata hP hrows chart BE F v hp
  have hc0 : c ≠ 0 := by intro hz; rw [hz] at hc; norm_num at hc; linarith only [hc,hs0]
  have he1 : eps ≤ 1 := heps.2.trans (by norm_num)
  have hce : NCData.cEps c eps ≠ 0 := mul_ne_zero (by linarith only [heps.2]) hc0
  have hce2 : (NCData.cEps c eps)^2 ≤ s := by
    unfold NCData.cEps
    rw [mul_pow,hc]
    have hh : (1-eps)^2 ≤ 1 := by nlinarith only [heps.1,he1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hh hs0.le
  have hce1 : |NCData.cEps c eps| ≤ 1 := by
    nlinarith only [sq_abs (NCData.cEps c eps),hce2,hs1,abs_nonneg (NCData.cEps c eps)]
  have hpK := epsilonRegion_mem_lowerCurve hK (Hcoef c eps hc heps.1.le heps.2).1
    hce hce2 (Elem.uEps_neg heps.1) hp hU1
  have hv : v < 0 := hpK.2.2.2.trans_lt (neg_neg_of_pos (by
    change 0 < K*|uIn|^(s+2)
    positivity))
  have hV : 0 < |v| := abs_pos.mpr hv.ne
  have hdV : d ≤ |v| := by
    rw [abs_of_neg hv]
    dsimp only [d,U]
    linarith only [hpK.2.2.2]
  have hp1 : |v|^(-(1:ℝ)/2) ≤ d^(-(1:ℝ)/2) :=
    Real.rpow_le_rpow_of_nonpos hd hdV (by norm_num)
  have hp3 : |v|^(-(3:ℝ)/2) ≤ d^(-(3:ℝ)/2) :=
    Real.rpow_le_rpow_of_nonpos hd hdV (by norm_num)
  have hp5 : |v|^(-(5:ℝ)/2) ≤ d^(-(5:ℝ)/2) :=
    Real.rpow_le_rpow_of_nonpos hd hdV (by norm_num)
  have hm1 : B*(U^(-(1:ℝ)/2)*d^(-(1:ℝ)/2)) ≤ M := by
    dsimp [M]
    nlinarith only [show 0 ≤ B*U^(-(1:ℝ)/2)*d^(-(3:ℝ)/2) by positivity,
      show 0 ≤ B*U^(-(1:ℝ)/2)*d^(-(5:ℝ)/2) by positivity]
  have hm2 : B*(U^(-(1:ℝ)/2)*d^(-(3:ℝ)/2)) ≤ M := by
    dsimp [M]
    nlinarith only [show 0 ≤ B*U^(-(1:ℝ)/2)*d^(-(1:ℝ)/2) by positivity,
      show 0 ≤ B*U^(-(1:ℝ)/2)*d^(-(5:ℝ)/2) by positivity]
  have hm3 : B*(U^(-(1:ℝ)/2)*d^(-(5:ℝ)/2)) ≤ M := by
    dsimp [M]
    nlinarith only [show 0 ≤ B*U^(-(1:ℝ)/2)*d^(-(1:ℝ)/2) by positivity,
      show 0 ≤ B*U^(-(1:ℝ)/2)*d^(-(3:ℝ)/2) by positivity]
  obtain ⟨ha,hb,hc3,hh,hj⟩ := hrows (uIn,v) hp
  have haM : |partialV D phi (uIn,v)| ≤ M := by
    calc
      _ ≤ B*(U^(-(1:ℝ)/2)*|v|^(-(1:ℝ)/2)) := ha
      _ ≤ B*(U^(-(1:ℝ)/2)*d^(-(1:ℝ)/2)) := by gcongr
      _ ≤ M := hm1
  have hbM : |partialV D (partialV D phi) (uIn,v)| ≤ M := by
    calc
      _ ≤ B*(U^(-(1:ℝ)/2)*|v|^(-(3:ℝ)/2)) := hb
      _ ≤ B*(U^(-(1:ℝ)/2)*d^(-(3:ℝ)/2)) := by gcongr
      _ ≤ M := hm2
  have hcM : |partialV D (partialV D (partialV D phi)) (uIn,v)| ≤ M := by
    calc
      _ ≤ B*(U^(-(1:ℝ)/2)*|v|^(-(5:ℝ)/2)) := hc3
      _ ≤ B*(U^(-(1:ℝ)/2)*d^(-(5:ℝ)/2)) := by gcongr
      _ ≤ M := hm3
  have hhN : |partialV D (partialV D r) (uIn,v)| ≤ N := by
    calc
      _ ≤ B/|v| := hh
      _ ≤ B/d := div_le_div_of_nonneg_left hB hd hdV
      _ ≤ N := by dsimp [N]; linarith only [show 0 ≤ B/d^2 by positivity]
  have hjN : |partialV D (partialV D (partialV D r)) (uIn,v)| ≤ N := by
    calc
      _ ≤ B/|v|^2 := hj
      _ ≤ B/d^2 := div_le_div_of_nonneg_left hB (sq_pos_of_pos hd)
        (pow_le_pow_left₀ hd.le hdV 2)
      _ ≤ N := by dsimp [N]; linarith only [show 0 ≤ B/d by positivity]
  have hvalue : |phi (uIn,v)| ≤ C0 := by
    have H := scalar_value_onEpsilonRegion hs hdata hB hp hv (by
      intro t ht
      have htp : (uIn,t) ∈ D := ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
      have ht0 : t < 0 := ht.2.trans_lt hv
      simpa only [abs_of_neg huIn,abs_of_neg ht0] using (hrows (uIn,t) htp).1)
    calc
      _ ≤ |NCData.cEps c eps| *|Real.log (-uIn)|+2*B := H
      _ ≤ |Real.log (-uIn)|+2*B := by
        simpa only [one_mul] using
          add_le_add (mul_le_mul_of_nonneg_right hce1 (abs_nonneg (Real.log (-uIn))))
            (le_refl (2*B))
      _ = C0 := by dsimp [C0,U]; rw [abs_of_neg huIn]
  obtain ⟨hcompact,hsections⟩ := epsilonRegion_compact_slices uIn (Elem.uEps eps) c Lambda eps
  have H := (bcl_on_compactBondiImage hs.2.1 hcompact hsections
    (hs.2.2.2.1.of_le (by norm_num)) hs.2.2.2.2.1 hP).2 (uIn,v) hp
  dsimp only at H
  obtain ⟨hval,_,_,_,h1,h2,h3,_⟩ := H
  have hval' : F (chart (uIn,v)) = phi (uIn,v) := hval
  refine ⟨?_,?_,?_,?_⟩
  · rw [hval']
    exact hvalue.trans hCM0
  · exact h1.trans ((mul_le_mul_of_nonneg_left haM (by norm_num)).trans hCM1)
  · calc
      _ ≤ 16*|partialV D (partialV D phi) (uIn,v)|+
          64*|partialV D (partialV D r) (uIn,v)| *|partialV D phi (uIn,v)| := h2
      _ ≤ 16*M+64*N*M := by gcongr
      _ = (16+64*N)*M := by ring
      _ ≤ C := hCM2
  · calc
      _ ≤ 64*|partialV D (partialV D (partialV D phi)) (uIn,v)|+
          768*|partialV D (partialV D r) (uIn,v)| *|partialV D (partialV D phi) (uIn,v)|+
          256*|partialV D (partialV D (partialV D r)) (uIn,v)| *|partialV D phi (uIn,v)|+
          3072*|partialV D (partialV D r) (uIn,v)|^2*|partialV D phi (uIn,v)| := h3
      _ ≤ 64*M+768*N*M+256*N*M+3072*N^2*M := by gcongr
      _ = (64+1024*N+3072*N^2)*M := by ring
      _ ≤ C := hCM3

end CriticalCollapse.RiEps
