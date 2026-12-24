import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_SIGMA_FIRST_JET_CANCELLATION_R3

open Set Filter Function
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- A first derivative price for the true same density ratio. The
logarithmic weight is retained, and only its eventually sublinear size
is needed. -/
theorem actualOuter_native_sigma_first_scalar_price
    (r W A L p b j dL dp db dj ds : ℝ)
    (r1 : 1 ≤ r) (W1 : 1 ≤ W) (Wr : W ≤ r) (A0 : 0 ≤ A)
    (L0 : r/2 ≤ L) (p0 : r/2 ≤ p) (m0 : r/2 ≤ p+j)
    (bB : |b| ≤ A*W) (jB : |j| ≤ A) (dpB : |dp| ≤ A)
    (dbB : |db| ≤ A*W/r) (djB : |dj| ≤ A*W/r^2)
    (value : L-p=b/(L+p))
    (jet : dL-dp=((p-L)*dp+db/2)/L)
    (sigmaJet : ds=((p+j)*(dL-(dp+dj))+(p+j-L)*(dp+dj))/(2*(p+j)^2)) :
    |L-p| ≤ A*W/r ∧
    |p+j-L| ≤ 2*A ∧
    |dL-dp| ≤ (2*A^2+A)*W/r^2 ∧
    |ds| ≤ (10*A^2+2*A)*W/r^2 := by
  have rp : 0<r := lt_of_lt_of_le zero_lt_one r1
  have lp : 0<L := lt_of_lt_of_le (by positivity) L0
  have pp : 0<p := lt_of_lt_of_le (by positivity) p0
  have mp : 0<p+j := lt_of_lt_of_le (by positivity) m0
  have wp : 0<W := lt_of_lt_of_le zero_lt_one W1
  have WR : W/r≤1 := (div_le_iff₀ rp).mpr (by simpa only [one_mul] using Wr)
  have ir : 1/r≤1 := (div_le_iff₀ rp).mpr (by simpa only [one_mul] using r1)
  have R : A*W/r≤A := by rw [mul_div_assoc]; exact mul_le_of_le_one_right A0 WR
  have hL : |L-p|≤A*W/r := by
    rw [value,abs_div,abs_of_pos (add_pos lp pp)]
    exact (div_le_div_of_nonneg_right bB (add_nonneg lp.le pp.le)).trans
      (div_le_div_of_nonneg_left (mul_nonneg A0 wp.le) rp (by linarith only [L0,p0]))
  have hM : |p+j-L|≤2*A := by
    calc
      |p+j-L| = |(p-L)+j| := by ring_nf
      _ ≤ |p-L|+|j| := abs_add_le _ _
      _ ≤ 2*A := by rw [abs_sub_comm p L]; linarith only [hL,jB,R]
  have hD : |dL-dp|≤(2*A^2+A)*W/r^2 := by
    have hi := (div_le_div_of_nonneg_left
      (show 0≤(A^2+A/2)*W/r by positivity) (show 0<r/2 by positivity) L0)
    have e (s : ℝ) : ((A^2+A/2)*W/r)/s = ((A*W/r)*A+(A*W/r)/2)/s := by ring
    calc
      |dL-dp| = |(p-L)*dp+db/2|/L := by rw [jet,abs_div,abs_of_pos lp]
      _ ≤ (|(p-L)*dp|+|db/2|)/L :=
        div_le_div_of_nonneg_right (abs_add_le _ _) lp.le
      _ ≤ ((A*W/r)*A+(A*W/r)/2)/L := by
        apply div_le_div_of_nonneg_right _ lp.le
        rw [abs_mul,abs_sub_comm p L,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact add_le_add (mul_le_mul hL dpB (abs_nonneg _) (by positivity))
          (div_le_div_of_nonneg_right dbB (by norm_num))
      _ ≤ ((A^2+A/2)*W/r)/(r/2) := by rw [← e L]; exact hi
      _ = _ := by field_simp [rp.ne']
  have hJ : |dj|≤A := by
    calc
      _ ≤ (A*W/r)*(1/r) := djB.trans_eq (by field_simp [rp.ne'])
      _ ≤ A*1 := mul_le_mul R ir (by positivity) A0
      _ = _ := mul_one _
  have hdm : |dp+dj|≤2*A := (abs_add_le _ _).trans (by linarith only [dpB,hJ])
  have hdiff : |dL-(dp+dj)| ≤ (2*A^2+2*A)*W/r^2 := by
    rw [show dL-(dp+dj)=(dL-dp)+(-dj) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_neg,show (2*A^2+2*A)*W/r^2=(2*A^2+A)*W/r^2+A*W/r^2 by ring]
    exact add_le_add hD djB
  have h1 : |dL-(dp+dj)|/(2*(p+j)) ≤ (2*A^2+2*A)*W/r^2 := by
    calc
      _ ≤ ((2*A^2+2*A)*W/r^2)/(2*(p+j)) :=
        div_le_div_of_nonneg_right hdiff (by positivity)
      _ ≤ ((2*A^2+2*A)*W/r^2)/1 := div_le_div_of_nonneg_left
        (by positivity) zero_lt_one (by linarith only [m0,r1])
      _ = _ := div_one _
  have h2 : (|p+j-L| * |dp+dj|)/(2*(p+j)^2) ≤ 8*A^2*W/r^2 := by
    have hrm : r^2/2 ≤ 2*(p+j)^2 := by
      nlinarith only [mul_nonneg (show 0≤p+j-r/2 by linarith only [m0])
        (show 0≤p+j+r/2 by positivity)]
    calc
      _ ≤ (2*A*(2*A))/(2*(p+j)^2) := div_le_div_of_nonneg_right
        (mul_le_mul hM hdm (abs_nonneg _) (by positivity)) (by positivity)
      _ ≤ (2*A*(2*A))/(r^2/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hrm
      _ = 8*A^2/r^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) W1) (by positivity)
  refine ⟨hL,hM,hD,?_⟩
  rw [show ds=(dL-(dp+dj))/(2*(p+j))+(p+j-L)*(dp+dj)/(2*(p+j)^2) by
    rw [sigmaJet]; field_simp [mp.ne']]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_div,abs_of_pos (show 0<2*(p+j) by positivity),
    abs_of_pos (show 0<2*(p+j)^2 by positivity),abs_mul,
    show (10*A^2+2*A)*W/r^2=(2*A^2+2*A)*W/r^2+8*A^2*W/r^2 by ring]
  exact add_le_add h1 h2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_native_sigma_first_scalar_price