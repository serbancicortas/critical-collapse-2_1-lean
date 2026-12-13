module

public import CriticalCollapse.Proofs.RrChainE.RayQuotients

@[expose] public section
namespace CriticalCollapse.RrChainE

/-- Graph node RM61-omega (EXTE-CLOSE §6.1, Integrand): derive the
integrand remainder from the background leading terms and the three
perturbed source rows. U=|u| and Z is the common positive error weight.
No integrand remainder or logarithmic ratio estimate is assumed. -/
theorem rm61omega_scaledRemainder {A B U Z eps c r rE p pE d dE : ℝ}
    (hA : 2 ≤ A) (hB : 0 ≤ B) (hU : 0 < U) (hZ : 0 ≤ Z) (hZ1 : Z ≤ 1)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (hc : |c| ≤ 1)
    (hr : |r/U-1/2| ≤ A*Z) (hp : |U*p-c| ≤ A*Z)
    (hd : |d-1/2| ≤ A*Z) (hd0 : A⁻¹ ≤ d) (hdE0 : A⁻¹ ≤ dE)
    (hrdiff : |rE/U-r/U| ≤ B*eps*Z)
    (hpdiff : |U*pE-(1-eps)*(U*p)| ≤ B*eps*Z)
    (hddiff : |dE-d| ≤ B*eps*Z) :
    |rE*pE^2/dE-r*p^2/d+eps*(2-eps)*c^2/U| ≤
      (3*(2*A+B+2)^3+(2*A+B+2)^5)*(B+2*A)*eps*Z/U := by
  let K := 2*A+B+2
  have hA0 : 0 < A := by linarith only [hA]
  have hK : 1 ≤ K := by dsimp only [K]; linarith only [hA,hB]
  have hAK : A ≤ K := by dsimp only [K]; linarith only [hA,hB]
  have hK0 : 0 < K := by linarith only [hK]
  have hlow : K⁻¹ ≤ d := (inv_anti₀ hA0 hAK).trans hd0
  have hlowE : K⁻¹ ≤ dE := (inv_anti₀ hA0 hAK).trans hdE0
  have hrb : |r/U| ≤ K := by
    have h : |r/U| ≤ |r/U-1/2|+|(1/2 : ℝ)| := by
      convert abs_add_le (r/U-1/2) (1/2 : ℝ) using 1; congr 1; ring
    have hw := mul_le_mul_of_nonneg_left hZ1 hA0.le
    norm_num at h
    dsimp only [K]
    linarith only [h,hr,hw,hB,hA]
  have hpb : |U*p| ≤ A+1 := by
    have h : |U*p| ≤ |U*p-c|+|c| := by
      convert abs_add_le (U*p-c) c using 1; congr 1; ring
    have hw := mul_le_mul_of_nonneg_left hZ1 hA0.le
    linarith only [h,hp,hw,hc]
  have hpbK : |U*p| ≤ K := hpb.trans (by dsimp only [K]; linarith only [hA,hB])
  have hsp : |(1-eps)*(U*p)| ≤ A+1 := by
    rw [abs_mul,abs_of_nonneg (by linarith only [he1] : 0 ≤ 1-eps)]
    exact (mul_le_mul_of_nonneg_right (by linarith only [he0] : 1-eps ≤ 1)
      (abs_nonneg _)).trans (by simpa only [one_mul] using hpb)
  have hepZ : eps*Z ≤ 1 := (mul_le_mul he1 hZ1 hZ (by norm_num)).trans_eq (one_mul 1)
  have hpEb : |U*pE| ≤ K := by
    have h : |U*pE| ≤ |U*pE-(1-eps)*(U*p)|+|(1-eps)*(U*p)| := by
      convert abs_add_le (U*pE-(1-eps)*(U*p)) ((1-eps)*(U*p)) using 1; congr 1; ring
    have hw := mul_le_mul_of_nonneg_left hepZ hB
    dsimp only [K]
    nlinarith only [h,hpdiff,hsp,hw,hA]
  have hpert := rm61omega_quotientPerturbation hK hB (mul_nonneg he0 hZ)
    he0 he1 hrb hpbK hpEb hlow hlowE
    (by simpa only [mul_assoc] using hrdiff)
    (by simpa only [mul_assoc] using hpdiff)
    (by simpa only [mul_assoc] using hddiff)
  have hhalf : |(1/2 : ℝ)| ≤ K := by norm_num; linarith only [hK]
  have hcl : |c| ≤ K := hc.trans hK
  have hbase : K⁻¹ ≤ (1/2 : ℝ) := by
    have hK2 : 2 ≤ K := by dsimp only [K]; linarith only [hA,hB]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2) hK2).trans_eq (by norm_num)
  have hlead := rm61omega_quotientPerturbation hK hA0.le hZ
    (eps := 0) (by norm_num) (by norm_num) hhalf hcl hpbK hbase hlow hr
    (by simpa only [sub_zero,one_mul] using hp) hd
  simp only [sub_zero,one_mul,one_pow] at hlead
  have hid : (1/2 : ℝ)*c^2/(1/2) = c^2 := by ring
  rw [hid] at hlead
  let g := (r/U)*(U*p)^2/d
  let gE := (rE/U)*(U*pE)^2/dE
  have hfactor : gE-g+eps*(2-eps)*c^2 =
      (gE-(1-eps)^2*g)-eps*(2-eps)*(g-c^2) := by ring
  have hscale : U*(rE*pE^2/dE-r*p^2/d+eps*(2-eps)*c^2/U) =
      gE-g+eps*(2-eps)*c^2 := by
    dsimp only [g,gE]
    field_simp
  have hk : 0 ≤ eps*(2-eps) := mul_nonneg he0 (by linarith only [he1])
  have hk2 : eps*(2-eps) ≤ 2*eps := by nlinarith only [sq_nonneg eps]
  have hcoef : 0 ≤ 3*K^3+K^5 := by positivity
  apply (le_div_iff₀ hU).mpr
  have heq : |rE*pE^2/dE-r*p^2/d+eps*(2-eps)*c^2/U| *U =
      |gE-g+eps*(2-eps)*c^2| := by
    rw [← hscale,abs_mul,abs_of_pos hU]
    ring
  rw [heq,hfactor]
  calc
    _ ≤ |gE-(1-eps)^2*g|+|eps*(2-eps)*(g-c^2)| := abs_sub _ _
    _ = |gE-(1-eps)^2*g|+eps*(2-eps)*|g-c^2| := by
      rw [abs_mul,abs_of_nonneg hk]
    _ ≤ (3*K^3+K^5)*B*(eps*Z)+(2*eps)*((3*K^3+K^5)*A*Z) := by
      gcongr
    _ = _ := by dsimp only [K]; ring

end CriticalCollapse.RrChainE
