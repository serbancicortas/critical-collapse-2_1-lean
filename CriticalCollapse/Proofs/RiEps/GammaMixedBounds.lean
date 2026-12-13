module

public import CriticalCollapse.Proofs.RiEps.GammaCoefficient

@[expose] public section
namespace CriticalCollapse.RiEps

/-- Graph node RIE-BCU ( §4): the eight products in
the reviewed S_uv expansion have the common weight U^-1 V^-2. The two
radius gains are retained explicitly, so the bound is uniform near the
centre. w denotes the source scale U^-1/2 V^-1/2. -/
theorem gammaCoefficient_mixed_algebra
    {B M U V w X r P Q a b cv d h k ell : ℝ}
    (hB : 0 ≤ B) (_hM : 0 ≤ M) (hU : 0 < U) (hV : 0 < V)
    (hVU : V ≤ U) (hw : 0 ≤ w) (hw2 : w^2 = 1/(U*V))
    (hr : 0 ≤ r) (hrU : r ≤ U) (hP : 1/4 ≤ P) (hQ : |Q| ≤ 1)
    (hX : 0 ≤ X) (hr2 : r^2*X ≤ M) (hrUX : r*U*X ≤ M)
    (ha : |a| ≤ B*w) (hb : |b| ≤ B*w/U)
    (hc : |cv| ≤ B*w/V) (hd : |d| ≤ B*w/(U*V))
    (hh : |h| ≤ B/V) (hk : |k| ≤ B*r*X)
    (he : |ell| ≤ B*X*(U/V)) :
    |2*Q*a*cv/P-Q*a^2*h/P^2+2*a*b+2*r*(cv*b+a*d)/P-
      2*r*a*b*h/P^2-2*r*a*cv*k/P^2-r*a^2*ell/P^2+
      2*r*a^2*k*h/P^3| ≤
      (26*B^2+48*B^3+(48*B^3+128*B^4)*M)/(U*V^2) := by
  have hP0 : 0 < P := by linarith only [hP]
  have hi : P⁻¹ ≤ 4 := by
    have hi := (inv_le_inv₀ hP0 (by norm_num : (0 : ℝ) < 1/4)).2 hP
    norm_num at hi
    exact hi
  have hi0 : 0 ≤ P⁻¹ := inv_nonneg.mpr hP0.le
  have hi2 : (P^2)⁻¹ ≤ (4 : ℝ)^2 := by rw [← inv_pow]; exact pow_le_pow_left₀ hi0 hi 2
  have hi3 : (P^3)⁻¹ ≤ (4 : ℝ)^3 := by rw [← inv_pow]; exact pow_le_pow_left₀ hi0 hi 3
  have ha2 : |a|^2 ≤ (B*w)^2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have ht1 : |2*Q*a*cv/P| ≤ 8*B^2/(U*V^2) := by
    rw [abs_div,abs_mul,abs_mul,abs_mul,abs_of_pos hP0]
    norm_num
    calc
      _ = 2*|Q| *|a| *|cv| *P⁻¹ := by ring
      _ ≤ 2*1*(B*w)*(B*w/V)*4 := by gcongr
      _ = 8*B^2/(U*V^2) := by ring_nf; rw [hw2]; field_simp
  have ht2 : |Q*a^2*h/P^2| ≤ 16*B^3/(U*V^2) := by
    simp only [abs_div,abs_mul,abs_pow,abs_of_pos hP0]
    calc
      _ = |Q| *|a|^2*|h| *(P^2)⁻¹ := by ring
      _ ≤ 1*(B*w)^2*(B/V)*(4 : ℝ)^2 := by gcongr
      _ = 16*B^3/(U*V^2) := by ring_nf; rw [hw2]; field_simp
  have ht3 : |2*a*b| ≤ 2*B^2/(U*V^2) := by
    simp only [abs_mul]
    norm_num
    calc
      _ ≤ 2*(B*w)*(B*w/U) := by gcongr
      _ = 2*B^2/(U^2*V) := by ring_nf; rw [hw2]; field_simp
      _ ≤ 2*B^2/(U*V^2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have hm := mul_le_mul_of_nonneg_left hVU (show 0 ≤ U*V by positivity)
        nlinarith only [hm]
  have ht4 : |2*r*(cv*b+a*d)/P| ≤ 16*B^2/(U*V^2) := by
    simp only [abs_div,abs_mul,abs_of_nonneg hr,abs_of_pos hP0]
    norm_num
    calc
      _ = 2*r*|cv*b+a*d| *P⁻¹ := by ring
      _ ≤ 2*r*(|cv| *|b|+|a| *|d|)*4 := by
        gcongr
        simpa only [abs_mul] using abs_add_le (cv*b) (a*d)
      _ ≤ 2*U*((B*w/V)*(B*w/U)+(B*w)*(B*w/(U*V)))*4 := by gcongr
      _ = 16*B^2/(U*V^2) := by ring_nf; rw [hw2]; field_simp
  have ht5 : |2*r*a*b*h/P^2| ≤ 32*B^3/(U*V^2) := by
    simp only [abs_div,abs_mul,abs_pow,abs_of_nonneg hr,abs_of_pos hP0]
    norm_num
    calc
      _ = 2*r*|a| *|b| *|h| *(P^2)⁻¹ := by ring
      _ ≤ 2*U*(B*w)*(B*w/U)*(B/V)*(4 : ℝ)^2 := by gcongr
      _ = 32*B^3/(U*V^2) := by ring_nf; rw [hw2]; field_simp
  have ht6 : |2*r*a*cv*k/P^2| ≤ 32*B^3*M/(U*V^2) := by
    simp only [abs_div,abs_mul,abs_pow,abs_of_nonneg hr,abs_of_pos hP0]
    norm_num
    calc
      _ = 2*r*|a| *|cv| *|k| *(P^2)⁻¹ := by ring
      _ ≤ 2*r*(B*w)*(B*w/V)*(B*r*X)*(4 : ℝ)^2 := by gcongr
      _ = 32*B^3*(r^2*X)/(U*V^2) := by ring_nf; rw [hw2]; field_simp
      _ ≤ 32*B^3*M/(U*V^2) := by gcongr
  have ht7 : |r*a^2*ell/P^2| ≤ 16*B^3*M/(U*V^2) := by
    simp only [abs_div,abs_mul,abs_pow,abs_of_nonneg hr,abs_of_pos hP0]
    calc
      _ = r*|a|^2*|ell| *(P^2)⁻¹ := by ring
      _ ≤ r*(B*w)^2*(B*X*(U/V))*(4 : ℝ)^2 := by gcongr
      _ = 16*B^3*(r*U*X)/(U*V^2) := by ring_nf; rw [hw2]; field_simp
      _ ≤ 16*B^3*M/(U*V^2) := by gcongr
  have ht8 : |2*r*a^2*k*h/P^3| ≤ 128*B^4*M/(U*V^2) := by
    simp only [abs_div,abs_mul,abs_pow,abs_of_nonneg hr,abs_of_pos hP0]
    norm_num
    calc
      _ = 2*r*|a|^2*|k| *|h| *(P^3)⁻¹ := by rw [sq_abs]; ring
      _ ≤ 2*r*(B*w)^2*(B*r*X)*(B/V)*(4 : ℝ)^3 := by gcongr
      _ = 128*B^4*(r^2*X)/(U*V^2) := by ring_nf; rw [hw2]; field_simp
      _ ≤ 128*B^4*M/(U*V^2) := by gcongr
  calc
    _ ≤ |2*Q*a*cv/P|+|Q*a^2*h/P^2|+|2*a*b|+|2*r*(cv*b+a*d)/P|+
        |2*r*a*b*h/P^2|+|2*r*a*cv*k/P^2|+|r*a^2*ell/P^2|+|2*r*a^2*k*h/P^3| := by
      calc
        _ ≤ |2*Q*a*cv/P-Q*a^2*h/P^2+2*a*b+2*r*(cv*b+a*d)/P-
          2*r*a*b*h/P^2-2*r*a*cv*k/P^2-r*a^2*ell/P^2|+|2*r*a^2*k*h/P^3| := abs_add_le _ _
        _ ≤ _ := by
          gcongr
          calc
            _ ≤ |2*Q*a*cv/P-Q*a^2*h/P^2+2*a*b+2*r*(cv*b+a*d)/P-
              2*r*a*b*h/P^2-2*r*a*cv*k/P^2|+|r*a^2*ell/P^2| := abs_sub _ _
            _ ≤ _ := by
              gcongr
              calc
                _ ≤ |2*Q*a*cv/P-Q*a^2*h/P^2+2*a*b+2*r*(cv*b+a*d)/P-
                  2*r*a*b*h/P^2|+|2*r*a*cv*k/P^2| := abs_sub _ _
                _ ≤ _ := by
                  gcongr
                  calc
                    _ ≤ |2*Q*a*cv/P-Q*a^2*h/P^2+2*a*b+2*r*(cv*b+a*d)/P|+|2*r*a*b*h/P^2| := abs_sub _ _
                    _ ≤ _ := by
                      gcongr
                      calc
                        _ ≤ |2*Q*a*cv/P-Q*a^2*h/P^2+2*a*b|+|2*r*(cv*b+a*d)/P| := abs_add_le _ _
                        _ ≤ _ := by
                          gcongr
                          exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 8*B^2/(U*V^2)+16*B^3/(U*V^2)+2*B^2/(U*V^2)+16*B^2/(U*V^2)+
        32*B^3/(U*V^2)+32*B^3*M/(U*V^2)+16*B^3*M/(U*V^2)+128*B^4*M/(U*V^2) := by
      exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add ht1 ht2) ht3) ht4) ht5) ht6) ht7) ht8
    _ = _ := by ring

end CriticalCollapse.RiEps
