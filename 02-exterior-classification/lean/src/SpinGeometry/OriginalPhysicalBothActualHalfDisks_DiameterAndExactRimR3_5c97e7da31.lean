import C30RSeatSpin.OriginalPhysicalTwoTrueClosedAngularDisksWithTheirSameRimRecognizeTheSameCarrierAsTheTopologicalSphereR5
import Mathlib.Analysis.Convex.GaugeRescale

/-! The fixed chart for gluing along a single physical rim interval.
Both half-disks are honest closed disks; exactly their real segment
is identified, and a glued diameter point remains on the whole rim
if and only if it is one of the two actual endpoints. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology Bornology
open scoped Topology
noncomputable section
set_option autoImplicit false

def actualSignedNativeAngularHalfDisk (s : ℝ) : Set ℂ :=
  ActualAngularClosedDisk ∩ {z | 0≤s*z.im}

def actualNativeAngularDiameter := Icc (-1:ℝ) 1

private theorem actual_half_disk_exact_convex_body_and_its_marked_frontier
    {s : ℝ} (hs : s=1∨s= -1) :
    let P := actualSignedNativeAngularHalfDisk s
    IsClosed P ∧ Convex ℝ P ∧ (interior P).Nonempty ∧ IsBounded P ∧
      ∀ z,z∈frontier P↔z∈P ∧ (z∈ActualAngularDiskRim∨z.im=0) := by
  let P := actualSignedNativeAngularHalfDisk s
  let O : Set ℂ := ball 0 1 ∩ {z | 0<s*z.im}
  have s2 : s*s=1 := by rcases hs with rfl|rfl <;> norm_num
  have sn : s≠0 := by rcases hs with rfl|rfl <;> norm_num
  have Oopen : IsOpen O := isOpen_ball.inter
    (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im))
  have Ointo : O⊆P := by
    intro x hx
    refine ⟨ball_subset_closedBall hx.1,?_⟩
    change 0≤s*x.im
    exact (show 0<s*x.im from hx.2).le
  have OI : O⊆interior P := interior_maximal Ointo Oopen
  have center : (s/2:ℝ) • Complex.I∈O := by
    refine ⟨?_,?_⟩
    · rw [mem_ball,dist_zero_right,norm_smul,Complex.norm_I,mul_one,Real.norm_eq_abs]
      rcases hs with rfl|rfl <;> norm_num
    · change 0<s*((s/2:ℝ) • Complex.I).im
      simp only [Complex.smul_im,Complex.I_im,smul_eq_mul,mul_one]
      rw [←mul_div_assoc,s2]
      norm_num
  have Pc : IsClosed P := isClosed_closedBall.inter
    (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im))
  have Pv : Convex ℝ P := by
    intro x xp y yp a b ha hb sum
    refine ⟨(convex_closedBall (0:ℂ) 1) xp.1 yp.1 ha hb sum,?_⟩
    have xP : 0≤s*x.im := xp.2
    have yP : 0≤s*y.im := yp.2
    change 0≤s*(a•x+b•y).im
    simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
    nlinarith only [mul_nonneg ha xP,mul_nonneg hb yP]
  refine ⟨Pc,Pv,⟨(s/2:ℝ)•Complex.I,OI center⟩,isBounded_closedBall.subset inter_subset_left,?_⟩
  intro z
  rw [frontier,Pc.closure_eq]
  constructor
  · rintro ⟨p,off⟩
    refine ⟨p,?_⟩
    by_contra! h
    have size : ‖z‖≤1 := by simpa only [ActualAngularClosedDisk,mem_closedBall,dist_zero_right] using p.1
    have edge : ‖z‖≠1 := fun atFace=>h.1 (by
      simpa only [ActualAngularDiskRim,mem_sphere,dist_zero_right] using atFace)
    have sy : s*z.im≠0 := fun h0=>(mul_eq_zero.mp h0).elim sn h.2
    exact off (OI ⟨by simpa only [mem_ball,dist_zero_right] using lt_of_le_of_ne size edge,
      lt_of_le_of_ne p.2 (Ne.symm sy)⟩)
  · rintro ⟨p,edge|axis⟩
    · refine ⟨p,?_⟩
      intro ip
      have size : ‖z‖=1 := by simpa only [ActualAngularDiskRim,mem_sphere,dist_zero_right] using edge
      let ray (t : ℝ) := t•z
      have rc : Continuous ray := continuous_id.smul continuous_const
      obtain ⟨r,rp,tube⟩ := Metric.mem_nhds_iff.mp
        ((isOpen_interior.preimage rc).mem_nhds (show ray 1∈interior P by simpa [ray] using ip))
      let t := 1+r/2
      have hit : t∈ball (1:ℝ) r := by
        rw [mem_ball,Real.dist_eq,abs_lt]
        dsimp [t]
        constructor <;> linarith only [rp]
      have stay : ray t∈P := interior_subset (tube hit)
      have le : ‖ray t‖≤1 := by simpa only [ActualAngularClosedDisk,mem_closedBall,dist_zero_right] using stay.1
      have tp : 0<t := by dsimp [t]; linarith only [rp]
      change ‖t•z‖≤1 at le
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos tp,size,mul_one] at le
      dsimp [t] at le
      linarith only [rp,le]
    · refine ⟨p,?_⟩
      intro ip
      let ray (t : ℝ) := z-(t*s)•Complex.I
      have rc : Continuous ray := continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const)
      obtain ⟨r,rp,tube⟩ := Metric.mem_nhds_iff.mp
        ((isOpen_interior.preimage rc).mem_nhds (show ray 0∈interior P by simpa [ray] using ip))
      have hit : r/2∈ball (0:ℝ) r := by
        rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
        constructor <;> linarith only [rp]
      have stay : ray (r/2)∈P := interior_subset (tube hit)
      have ny : 0≤s*(ray (r/2)).im := stay.2
      have neg : s*(ray (r/2)).im= -(r/2) := by
        change s*(z-(r/2*s)•Complex.I).im= -(r/2)
        simp only [Complex.sub_im,axis,Complex.smul_im,Complex.I_im,smul_eq_mul,mul_one]
        calc
          _= -(r/2)*(s*s) := by ring
          _= -(r/2) := by rw [s2,mul_one]
      linarith only [ny,neg,rp]

theorem each_actual_half_disk_has_its_own_true_round_disk_marking_preserving_the_semicircle_and_complete_diameter
    {s : ℝ} (hs : s=1∨s= -1) :
    ∃ E : ActualAngularClosedDisk≃ₜ actualSignedNativeAngularHalfDisk s,
      ∀ z : ActualAngularClosedDisk,z.val∈ActualAngularDiskRim↔
        (E z).val∈ActualAngularDiskRim∨(E z).val.im=0 := by
  let P := actualSignedNativeAngularHalfDisk s
  obtain ⟨closed,convex,ni,bb,rim⟩ := actual_half_disk_exact_convex_body_and_its_marked_frontier hs
  obtain ⟨h,_,maps,edge⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall convex ni bb
  change h '' closure P=ActualAngularClosedDisk at maps
  rw [closed.closure_eq] at maps
  have onto (z : ActualAngularClosedDisk) : h.symm z.val∈P := by
    have p : z.val∈h '' P := maps.symm ▸ z.property
    obtain ⟨x,hx,eq⟩ := p
    exact h.injective (eq.trans (h.apply_symm_apply _).symm) ▸ hx
  let E : ActualAngularClosedDisk≃ₜ P := {
    toFun := fun z=>⟨h.symm z.val,onto z⟩
    invFun := fun x=>⟨h x.val,maps ▸ mem_image_of_mem h x.property⟩
    left_inv := fun x=>Subtype.ext (h.apply_symm_apply x.val)
    right_inv := fun x=>Subtype.ext (h.symm_apply_apply x.val)
    continuous_toFun := (h.symm.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (h.continuous.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨E,fun z=>?_⟩
  have eq : z.val∈ActualAngularDiskRim↔h.symm z.val∈frontier P := by
    change z.val∈sphere (0:ℂ) 1↔h.symm z.val∈frontier P
    rw [←edge]
    constructor
    · rintro ⟨x,hx,q⟩
      rwa [←q,h.symm_apply_apply]
    · intro hx
      exact ⟨h.symm z.val,hx,h.apply_symm_apply z.val⟩
  change z.val∈ActualAngularDiskRim↔h.symm z.val∈ActualAngularDiskRim∨(h.symm z.val).im=0
  rw [eq,rim]
  exact ⟨And.right,fun j=>⟨onto z,j⟩⟩

def actualHalfDiskMarkedDiameter (s : ℝ) (t : actualNativeAngularDiameter) :
    actualSignedNativeAngularHalfDisk s := by
  refine ⟨(t.val:ℂ),?_,?_⟩
  · change (t.val:ℂ)∈closedBall (0:ℂ) 1
    rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr t.property
  · change 0≤s*(t.val:ℂ).im
    simp

theorem both_actual_half_disks_read_their_shared_diameter_without_any_fold_or_axis_exception (z : ℂ) :
    z∈actualSignedNativeAngularHalfDisk 1∩actualSignedNativeAngularHalfDisk (-1) ↔
      ∃ t : actualNativeAngularDiameter,z=(actualHalfDiskMarkedDiameter 1 t).val := by
  constructor
  · rintro ⟨zu,zl⟩
    have up : 0≤(1:ℝ)*z.im := zu.2
    have down : 0≤(-1:ℝ)*z.im := zl.2
    have axis : z.im=0 := by linarith only [up,down]
    have eq : (z.re:ℂ)=z := by apply Complex.ext <;> simp [axis]
    have size : ‖z‖≤1 := by simpa only [ActualAngularClosedDisk,mem_closedBall,dist_zero_right] using zu.1
    have rsize : |z.re|≤1 := (Complex.abs_re_le_norm z).trans size
    exact ⟨⟨z.re,abs_le.mp rsize⟩,eq.symm⟩
  · rintro ⟨t,rfl⟩
    have h : (actualHalfDiskMarkedDiameter 1 t).val=(actualHalfDiskMarkedDiameter (-1) t).val := rfl
    exact ⟨(actualHalfDiskMarkedDiameter 1 t).property,h.symm ▸ (actualHalfDiskMarkedDiameter (-1) t).property⟩

theorem the_actual_marked_diameter_is_on_the_whole_round_rim_exactly_at_its_two_original_endpoints
    (s : ℝ) (t : actualNativeAngularDiameter) :
    (actualHalfDiskMarkedDiameter s t).val∈ActualAngularDiskRim ↔ t.val= -1∨t.val=1 := by
  change (t.val:ℂ)∈sphere (0:ℂ) 1↔_
  rw [mem_sphere,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_eq (show (0:ℝ)≤1 by norm_num),or_comm]

#print axioms each_actual_half_disk_has_its_own_true_round_disk_marking_preserving_the_semicircle_and_complete_diameter
#print axioms both_actual_half_disks_read_their_shared_diameter_without_any_fold_or_axis_exception
#print axioms the_actual_marked_diameter_is_on_the_whole_round_rim_exactly_at_its_two_original_endpoints
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
