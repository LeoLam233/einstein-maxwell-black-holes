import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import C30RTod5WholePhysicalTruncationR3

namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology ContDiff
noncomputable section

/-- The physical signed chart is available at every true far or
inner radial cut. The choice of which depth goes to infinity
only changes the sign in the actual logarithmic reader, not
the physical defining differential used at the join. -/
theorem c30rTod5_real_exponential_depth_gives_a_genuine_smooth_physical_gap_chart
    (outer : Bool) (b c : ℝ) (H : b<c) :
    let s : ℝ := if outer then 1 else -1
    let r := fun x : ℝ=>Real.exp (s*x)
    ∃ (φ : ℝ→ℝ) (v : ℝ) (e : OpenPartialHomeomorph ℝ ℝ),
      Continuous φ ∧ StrictAnti φ ∧ φ c=0 ∧ φ b=1 ∧
      v≠0 ∧ (∀ x,φ x=v*(r x-r c)) ∧
      e.source=Ioi b ∧ (∀ x,e x=φ x) ∧ c∈e.source ∧
      (∀ x∈e.source,φ x≤1) ∧
      ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  classical
  intro s r
  have ss : s*s=1 := by cases outer <;> norm_num [s]
  have rc : Continuous r := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have direction : StrictMono r ∨ StrictAnti r := by
    cases outer
    · right
      intro a b h
      apply Real.exp_lt_exp.mpr
      dsimp [r,s]
      linarith only [h]
    · left
      intro a b h
      exact Real.exp_lt_exp.mpr (by simpa [s,r] using h)
  obtain ⟨φ,v,cφ,aφ,c₀,b₁,v₀,φeq⟩ :=
    c30rTod5_the_own_physical_radius_pays_the_normalized_native_cut_gap r rc b c H direction
  let u (z : ℝ) := z/v+r c
  let q (z : ℝ) := s*Real.log (u z)
  let P := {z:ℝ|0<u z}
  let V := P ∩ q ⁻¹' Ioi b
  have uc : ContDiff ℝ ∞ u := (contDiff_id.div_const v).add contDiff_const
  have Po : IsOpen P := isOpen_Ioi.preimage uc.continuous
  have qc : ContDiffOn ℝ ∞ q P := by
    intro z Z
    have h : ContDiffAt ℝ ∞ (fun z=>Real.log (u z)) z :=
      (Real.contDiffAt_log.mpr (show 0<u z from Z).ne').comp z uc.contDiffAt
    exact (contDiffAt_const.mul h).contDiffWithinAt
  have Vo : IsOpen V := qc.continuousOn.isOpen_inter_preimage Po isOpen_Ioi
  have ff : ContDiff ℝ ∞ φ := by
    change ContDiff ℝ ∞ φ
    rw [show φ=(fun x=>v*(r x-r c)) from funext φeq]
    exact contDiff_const.mul (((contDiff_const.mul contDiff_id).exp).sub contDiff_const)
  have pp (x : ℝ) : u (φ x)=r x := by
    change φ x/v+r c=r x
    rw [φeq]
    field_simp
    ring
  have qφ (x : ℝ) : q (φ x)=x := by
    change s*Real.log (u (φ x))=x
    rw [pp]
    change s*Real.log (Real.exp (s*x))=x
    rw [Real.log_exp,←mul_assoc,ss,one_mul]
  have φq (z : ℝ) (Z : z∈P) : φ (q z)=z := by
    rw [φeq]
    have E : r (q z)=u z := by
      change Real.exp (s*(s*Real.log (u z)))=u z
      rw [←mul_assoc,ss,one_mul,Real.exp_log Z]
    rw [E]
    change v*(z/v+r c-r c)=z
    field_simp
    ring
  let e : OpenPartialHomeomorph ℝ ℝ :=
    { toPartialEquiv :=
        { toFun := φ
          invFun := q
          source := Ioi b
          target := V
          map_source' := fun x X=>⟨by change 0<u (φ x); rw [pp]; exact Real.exp_pos _, by simpa only [mem_preimage,qφ] using X⟩
          map_target' := fun _ Z=>Z.2
          left_inv' := fun x _=>qφ x
          right_inv' := fun z Z=>φq z Z.1 }
      open_source := isOpen_Ioi
      open_target := Vo
      continuousOn_toFun := ff.continuous.continuousOn
      continuousOn_invFun := qc.continuousOn.mono inter_subset_left }
  exact ⟨φ,v,e,cφ,aφ,c₀,b₁,v₀,φeq,rfl,fun _=>rfl,H,
    fun x X=>(aφ.antitone (show b≤x from le_of_lt X)).trans_eq b₁,
    ff,qc.mono inter_subset_left⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_real_exponential_depth_gives_a_genuine_smooth_physical_gap_chart
