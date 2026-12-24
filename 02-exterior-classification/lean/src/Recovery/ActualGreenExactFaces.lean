import integration_tod3.RecoveryActualGreenAveragedFaces

/-! Exact Green's theorem on the original finite-shell truncation,
with the actual ordinary 3D spherical normal current. Starting
from the weak compactly supported identity, shrink only the
thickness of the cutoff layers, not the chosen physical radii. -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory Metric Function Tod4 SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
namespace ActualMPSpherePacking
variable {I : Type*}

def thin (B : ActualMPSpherePacking I) (e : ℝ) (e0 : 0 < e) (e1 : e ≤ 1) :
    ActualMPSpherePacking I where
  center := B.center
  outerCenter := B.outerCenter
  outerLo := B.outerLo
  outerHi := B.outerLo+e*(B.outerHi-B.outerLo)
  innerLo := B.innerLo
  innerHi := fun i=>B.innerLo i+e*(B.innerHi i-B.innerLo i)
  outerLoPos := B.outerLoPos
  outerGap := lt_add_of_pos_right _ (mul_pos e0 (sub_pos.mpr B.outerGap))
  innerLoPos := B.innerLoPos
  innerGap := fun i=>lt_add_of_pos_right _ (mul_pos e0 (sub_pos.mpr (B.innerGap i)))
  inside := fun i=>by
    have P := mul_le_mul_of_nonneg_right e1 (sub_nonneg.mpr (B.innerGap i).le)
    linarith only [P,B.inside i]
  pair := fun i j ne=>by
    have P (k : I) := mul_le_mul_of_nonneg_right e1 (sub_nonneg.mpr (B.innerGap k).le)
    linarith only [P i,P j,B.pair i j ne]

theorem thin_hi (B : ActualMPSpherePacking I) (e : ℝ) (e0 : 0 < e) (e1 : e ≤ 1) (i : Option I) :
    (B.thin e e0 e1).hi i=B.lo i+e*(B.hi i-B.lo i) := by cases i <;> rfl

theorem thin_lo (B : ActualMPSpherePacking I) (e : ℝ) (e0 : 0 < e) (e1 : e ≤ 1) (i : Option I) :
    (B.thin e e0 e1).lo i=B.lo i := by cases i <;> rfl

theorem thin_location (B : ActualMPSpherePacking I) (e : ℝ) (e0 : 0 < e) (e1 : e ≤ 1) (i : Option I) :
    (B.thin e e0 e1).location i=B.location i := by cases i <;> rfl

theorem true_Green_faces_balance_exact [Fintype I]
    (B : ActualMPSpherePacking I) (G V : SpaceModel→ℝ)
    (G2 : ContDiffOn ℝ 2 G B.Ω) (V2 : ContDiffOn ℝ 2 V B.Ω)
    (ΔG : ∀ x∈B.Ω,actualMPWrittenLaplacian G x=0)
    (ΔV : ∀ x∈B.Ω,actualMPWrittenLaplacian V x=0) :
    B.exactFace (actualMPWrittenGreenCurrent G V) none=
      ∑ i : I,B.exactFace (actualMPWrittenGreenCurrent G V) (some i) := by
  let J := actualMPWrittenGreenCurrent G V
  let e : ℕ→ℝ := fun n=>((n:ℝ)+2)⁻¹
  have p (n : ℕ) : 0 < (n:ℝ)+2 := by positivity
  have e0 (n : ℕ) : 0 < e n := inv_pos.mpr (p n)
  have e1 (n : ℕ) : e n≤1 := by
    change ((n:ℝ)+2)⁻¹≤1
    rw [inv_eq_one_div,div_le_iff₀ (p n),one_mul]
    linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have elt : Tendsto (fun n : ℕ=>(n:ℝ)+2) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro x
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop x] with n h
    linarith
  have el : Tendsto e atTop (𝓝 0) := tendsto_inv_atTop_zero.comp elt
  let S := fun n=>B.thin (e n) (e0 n) (e1 n)
  have O : IsOpen B.Ω := (finite_range B.center).isClosed.isOpen_compl
  have JC (j : Ix3) : ContinuousOn (J j) B.Ω := by
    intro x hx
    exact (actual_MP_written_Green_current_local_C1 G V x
      ((G2 x hx).contDiffAt (O.mem_nhds hx)) ((V2 x hx).contDiffAt (O.mem_nhds hx))
      j).continuousAt.continuousWithinAt
  have lim (i : Option I) :
      Tendsto (fun n=>(S n).averagedFace J i) atTop (𝓝 (B.exactFace J i)) := by
    apply Metric.tendsto_nhds.2
    intro ε ε0
    let Q := fun r a=>actualMPNormalSphereRead J (B.location i) r a
    have qc := B.physical_normal_face_continuousOn J JC i
    have A := actual_MP_spherical_shell_limit_from_same_density Q (B.lo i) (B.hi i) (B.lo i)
      ⟨le_rfl,(B.cutGap i).le⟩ qc ε ε0
    obtain ⟨δ,δp,H⟩ := A
    have Te : Tendsto (fun n=>e n*(B.hi i-B.lo i)) atTop (𝓝 0) := by
      simpa only [zero_mul] using el.mul_const (B.hi i-B.lo i)
    filter_upwards [Te.eventually (Iio_mem_nhds δp)] with n hn
    have hi : (S n).hi i≤B.hi i := by
      rw [thin_hi B (e n) (e0 n) (e1 n) i]
      have q := mul_le_mul_of_nonneg_right (e1 n) (sub_nonneg.mpr (B.cutGap i).le)
      linarith only [q]
    have R (r : ℝ) (hr : r∈Icc (B.lo i) ((S n).hi i)) : dist r (B.lo i)<δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr.1)]
      rw [thin_hi B (e n) (e0 n) (e1 n) i] at hr
      change e n*(B.hi i-B.lo i)<δ at hn
      linarith only [hr.2,hn]
    have z := H (B.lo i) ((S n).hi i) (B.loPos i)
      ((thin_lo B (e n) (e0 n) (e1 n) i) ▸ (S n).cutGap i) le_rfl hi R
    unfold averagedFace exactFace
    rw [thin_lo B (e n) (e0 n) (e1 n) i,thin_location B (e n) (e0 n) (e1 n) i]
    exact z
  have A (n : ℕ) : (S n).averagedFace J none=∑ i : I,(S n).averagedFace J (some i) :=
    (S n).actual_written_averaged_faces_balance G V G2 V2 ΔG ΔV
  have H : Tendsto (fun n=>∑ i : I,(S n).averagedFace J (some i)) atTop
    (𝓝 (∑ i : I,B.exactFace J (some i))) :=
    tendsto_finsetSum _ (fun i _=>lim (some i))
  exact tendsto_nhds_unique ((lim none).congr (fun n=>A n)) H

#print axioms thin_hi
#print axioms true_Green_faces_balance_exact
end ActualMPSpherePacking
end
end EMClassification.Tod3.Recovery
