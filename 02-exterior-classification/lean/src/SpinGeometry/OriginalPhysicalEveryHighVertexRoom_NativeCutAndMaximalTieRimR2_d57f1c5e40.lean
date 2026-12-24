import C30RSeatSpin.OriginalPhysicalEveryActualAngularVertexLinkIsItsOwnWholeCircleWithTheExactOldBarycentricArcsR2
import C30RSeatSpin.OriginalPhysicalTheSameNativeHighVertexSectorReadsItsWholeRadialRoomAndBothTrueRimAlternativesR2
import C30RSeatSpin.OriginalPhysicalAProperActualDiskRimArcCanBePlacedOnItsOwnExactMarkedHalfDiskDiameter

/-! On the original physical carrier take the cone over the entire
actual link, cutting it at the smaller of its two exact radial bounds.
The center is the very same old vertex. Away from the center the
original star coordinates prove both injectivity and surjectivity.
The round disk homeomorphism records exactly the genuine cap radius
as the boundary; no approximation, smoothing, or new angular label
is used in this step. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology
open scoped Topology BigOperators unitInterval
noncomputable section
set_option autoImplicit false
universe u
variable {X K : Type u} [TopologicalSpace X]
variable {R : ActualOriginalAngularFiniteSimplicialRealization K X}

private theorem actual_high_vertex_nonzero_radius_has_cancellative_real_scaling
    {V : Type*} [AddCommMonoid V] [Module ℝ V] {r : ℝ} (h0 : r≠0)
    {a b : V} (h : r • a=r • b) : a=b := by
  have hh := congrArg (fun p : V=>r⁻¹ • p) h
  simpa only [smul_smul,inv_mul_cancel₀ h0,one_smul] using hh

private def true_high_vertex_round_disk_writer (p : unitInterval×ActualAngularDiskRim) : ActualAngularClosedDisk :=
  ⟨p.1.val • p.2.val,by
    have h : ‖p.2.val‖=1 := mem_sphere_zero_iff_norm.mp p.2.property
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg p.1.property.1,h,mul_one]
    exact p.1.property.2⟩

private theorem true_high_vertex_round_disk_writer_norm (p : unitInterval×ActualAngularDiskRim) :
    ‖(true_high_vertex_round_disk_writer p).val‖=p.1.val := by
  change ‖p.1.val • p.2.val‖=p.1.val
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg p.1.property.1,mem_sphere_zero_iff_norm.mp p.2.property,mul_one]

private theorem true_high_vertex_round_disk_writer_covers_every_point :
    Surjective true_high_vertex_round_disk_writer := by
  intro z
  by_cases zz : z.val=0
  · let v : ActualAngularDiskRim := ⟨1,mem_sphere_zero_iff_norm.mpr norm_one⟩
    exact ⟨(0,v),Subtype.ext (by change (0:ℝ) • v.val=z.val; rw [zero_smul,zz])⟩
  · have z0 : 0<‖z.val‖ := norm_pos_iff.mpr zz
    let w : ActualAngularDiskRim := ⟨‖z.val‖⁻¹ • z.val,by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr z0.le),inv_mul_cancel₀ z0.ne']⟩
    let t : unitInterval := ⟨‖z.val‖,z0.le,by simpa only [Metric.mem_closedBall,dist_zero_right] using z.property⟩
    refine ⟨(t,w),Subtype.ext ?_⟩
    change ‖z.val‖ • (‖z.val‖⁻¹ • z.val)=z.val
    rw [smul_smul,mul_inv_cancel₀ z0.ne',one_smul]

private theorem true_high_vertex_round_disk_writer_same_original_ray_or_apex (p q : unitInterval×ActualAngularDiskRim) :
    true_high_vertex_round_disk_writer p=true_high_vertex_round_disk_writer q ↔
      p.1=q.1 ∧ (p.1.val=0∨p.2=q.2) := by
  constructor
  · intro eq
    have nr := congrArg (fun z : ActualAngularClosedDisk=>‖z.val‖) eq
    rw [true_high_vertex_round_disk_writer_norm,true_high_vertex_round_disk_writer_norm] at nr
    refine ⟨Subtype.ext nr,?_⟩
    by_cases zero : p.1.val=0
    · exact Or.inl zero
    · have h : p.1.val • p.2.val=q.1.val • q.2.val := congrArg Subtype.val eq
      rw [←nr] at h
      exact Or.inr (Subtype.ext (actual_high_vertex_nonzero_radius_has_cancellative_real_scaling zero h))
  · rintro ⟨same,zero|dir⟩
    · apply Subtype.ext
      change p.1.val • p.2.val=q.1.val • q.2.val
      rw [←same,zero,zero_smul,zero_smul]
    · exact congrArg true_high_vertex_round_disk_writer (Prod.ext same dir)

namespace ActualNativeAngularTreeCotree
variable (D : ActualNativeAngularTreeCotree R)

theorem each_actual_high_primal_vertex_sector_is_one_native_disk_keeping_its_own_vertex_cut_and_all_whole_maximum_tie_edges
    [T2Space X] [ChartedSpace OriginalNativeAnglePlane X] (v : R.ActiveVertex) :
    ∃ E : ActualAngularClosedDisk≃ₜ D.nativeTreeCutHighVertexRoom v,
      ∀ y : ActualAngularClosedDisk,y.val∈ActualAngularDiskRim ↔
        (E y).val∈D.nativeTreeCutLow ∨ ∃j≠v.val,
          nativeCutWeight (R:=R) (E y).val j=nativeCutWeight (R:=R) (E y).val v.val := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨C,_,_,_,_,_⟩ := R.the_actual_native_link_is_a_whole_circle_and_its_each_ordered_arc_reads_the_same_old_two_weights D v
  let Q := D.nativeTreeCutHighVertexRoom v
  let W (z : R.nativeOriginalLink v) := (R.sameCarrier z.val).val
  let ρ (z : R.nativeOriginalLink v) :=
    actualNativeVertexCapRadius (actualNativeFullLabelMaximum v (W z)) (D.actualNativePrimalCompanionMaximum v (W z))
  let center := R.actualPhysicallyNamedVertex v.val v.property
  have centerCoord : (R.sameCarrier center).val=actualNativeWireCoordinateUnit v.val := R.exact_original_vertex_weight _ _
  have ρreal (z : R.nativeOriginalLink v) :
      0<actualNativeFullLabelMaximum v (W z) ∧ 0<ρ z ∧ ρ z<1 ∧ center∈Q := by
    have ray : (R.sameCarrier center).val=
        (1-(0:ℝ))•actualNativeWireCoordinateUnit v.val+(0:ℝ)•(R.sameCarrier z.val).val := by
      rw [centerCoord]
      simp
    obtain ⟨m0,lo,hi,member,_⟩ :=
      D.actual_native_high_star_radius_reads_membership_and_its_rim_from_the_same_original_barycentric_ray
        v z center 0 le_rfl (by norm_num) ray
    exact ⟨m0,lo,hi,member.2 lo.le⟩
  have WC : Continuous W := continuous_subtype_val.comp (R.sameCarrier.continuous.comp continuous_subtype_val)
  have ρc : Continuous ρ := by
    obtain ⟨M,N⟩ := D.actual_native_vertex_angle_radial_maxima_are_continuous v
    let pair (z : R.nativeOriginalLink v) :=
      (actualNativeFullLabelMaximum v (W z),D.actualNativePrimalCompanionMaximum v (W z))
    have pc : Continuous pair := (M.comp WC).prodMk (N.comp WC)
    have cc := actual_native_vertex_cap_is_continuous_in_both_true_angle_maxima.comp pc
    convert cc using 1
    funext z
    change actualNativeVertexCapRadius (pair z).1 (pair z).2=
      actualNativeVertexCapRadius (max 0 (pair z).1) (pair z).2
    rw [max_eq_right (ρreal z).1.le]
  let T := unitInterval×ActualAngularDiskRim
  let z (a : T) := C.symm a.2
  let r (a : T) := a.1.val*ρ (z a)
  have r0 (a : T) : 0≤r a := mul_nonneg a.1.property.1 (ρreal (z a)).2.1.le
  have rc (a : T) : r a≤ρ (z a) := by
    exact (mul_le_mul_of_nonneg_right a.1.property.2 (ρreal (z a)).2.1.le).trans_eq (one_mul _)
  have r1 (a : T) : r a≤1 := (rc a).trans (ρreal (z a)).2.2.1.le
  let q (a : T) := (1-r a)•actualNativeWireCoordinateUnit v.val+r a•W (z a)
  have live (a : T) : q a∈⋃s∈R.complex,actualNativeAngularCoordinateSimplex s := by
    obtain ⟨s,hs,hv,hz⟩ := (z a).property.2
    let τ : unitInterval := ⟨1-r a,by linarith only [r1 a],by linarith only [r0 a]⟩
    have h := R.nativeActualBarycentricInterpolation_lies_in_its_same_cell hz
      (R.nativeVertex_is_in_each_own_recorded_barycentric_cell v hv) τ
    have eq : R.nativeActualBarycentricInterpolation (z a).val center τ=q a := by
      change (1-(1-r a))•W (z a)+(1-r a)•(R.sameCarrier center).val=q a
      rw [centerCoord,show (1:ℝ)-(1-r a)=r a by ring]
      exact add_comm _ _
    exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨hs,eq ▸ h⟩⟩
  let g (a : T) := R.sameCarrier.symm ⟨q a,live a⟩
  have read (a : T) : (R.sameCarrier (g a)).val=q a :=
    congrArg Subtype.val (R.sameCarrier.apply_symm_apply _)
  have ray (a : T) :=
    D.actual_native_high_star_radius_reads_membership_and_its_rim_from_the_same_original_barycentric_ray
      v (z a) (g a) (r a) (r0 a) (r1 a) (read a)
  let F (a : T) : Q := ⟨g a,(ray a).2.2.2.1.2 (rc a)⟩
  have Fc : Continuous F := by
    apply Continuous.subtype_mk
    apply R.sameCarrier.symm.continuous.comp
    apply Continuous.subtype_mk
    have zc : Continuous z := C.symm.continuous.comp continuous_snd
    have rC : Continuous r := (continuous_subtype_val.comp continuous_fst).mul (ρc.comp zc)
    exact ((continuous_const.sub rC).smul continuous_const).add (rC.smul (WC.comp zc))
  have atBase (a : T) (h : a.1.val=0) : g a=center := by
    have rad : r a=0 := by simp [r,h]
    apply R.sameCarrier.injective
    apply Subtype.ext
    rw [read,centerCoord]
    simp [q,rad]
  have sameRay (a b : T) : F a=F b↔a.1=b.1 ∧ (a.1.val=0∨a.2=b.2) := by
    constructor
    · intro eq
      have rr : q a=q b := by
        rw [←read a,←read b,show g a=g b from congrArg Subtype.val eq]
      have radii := congrFun rr v.val
      have sVal (p : T) : q p v.val=1-r p := by
        have h : W (z p) v.val=0 := (z p).property.1
        simp [q,actualNativeWireCoordinateUnit_self,h]
      rw [sVal,sVal] at radii
      have ra : r a=r b := by linarith only [radii]
      by_cases zero : a.1.val=0
      · have rb : r b=0 := by rw [←ra]; simp [r,zero]
        have bz : b.1.val=0 := (mul_eq_zero.mp rb).resolve_right (ρreal (z b)).2.1.ne'
        exact ⟨Subtype.ext (zero.trans bz.symm),Or.inl zero⟩
      · have ar : r a≠0 := mul_ne_zero zero (ρreal (z a)).2.1.ne'
        change (1-r a)•actualNativeWireCoordinateUnit v.val+r a•W (z a)=
          (1-r b)•actualNativeWireCoordinateUnit v.val+r b•W (z b) at rr
        rw [←ra] at rr
        have wz : W (z a)=W (z b) := actual_high_vertex_nonzero_radius_has_cancellative_real_scaling ar (add_left_cancel rr)
        have zd : z a=z b := Subtype.ext (R.sameCarrier.injective (Subtype.ext wz))
        have d : a.2=b.2 := C.symm.injective zd
        have sl : a.1.val=b.1.val := by
          change a.1.val*ρ (z a)=b.1.val*ρ (z b) at ra
          rw [zd] at ra
          exact mul_right_cancel₀ (ρreal (z b)).2.1.ne' ra
        exact ⟨Subtype.ext sl,Or.inr d⟩
    · rintro ⟨same,zero|dir⟩
      · exact Subtype.ext ((atBase a zero).trans
          ((atBase b (show b.1.val=0 from same ▸ zero)).symm))
      · exact congrArg F (Prod.ext same dir)
  have Fs : Surjective F := by
    intro x
    let u : ActualAngularDiskRim := ⟨1,mem_sphere_zero_iff_norm.mpr norm_one⟩
    by_cases base : x.val=center
    · exact ⟨(0,u),Subtype.ext ((atBase (0,u) rfl).trans base.symm)⟩
    · have wt : 0<(R.sameCarrier x.val).val v.val := by
        let y := nativeCutWeight (R:=R) x.val
        have wd := nativeCutWeight_data (R:=R) (R.nativeActualSimplexAt x.val).property.2
        by_contra! no
        have zero (j : K) : y j=0 := le_antisymm ((x.property.2 j).trans no) (wd.1 j)
        have sum : (∑j,y j)=1 := wd.2.1
        simp [zero] at sum
      let x0 : R.nativeOriginalPuncturedStar v := ⟨x.val,wt,by simpa only [mem_singleton_iff] using base⟩
      let E := R.nativeOriginalPuncturedStarHomeo v
      let p := E x0
      let t := 1-p.1.val
      have t0 : 0<t := sub_pos.mpr p.1.property.2
      have t1 : t≤1 := by dsimp [t]; have h := p.1.property.1; linarith
      have go : (R.nativeOriginalStarRadialPoint v p).val=x.val :=
        congrArg Subtype.val (E.symm_apply_apply x0)
      have coord : (R.sameCarrier x.val).val=
          (1-t)•actualNativeWireCoordinateUnit v.val+t•W p.2 := by
        rw [←go,R.nativeOriginalStarRadialPoint_read]
        change t•W p.2+p.1.val•actualNativeWireCoordinateUnit v.val=
          (1-t)•actualNativeWireCoordinateUnit v.val+t•W p.2
        rw [show 1-t=p.1.val by dsimp [t]; ring,add_comm]
      have hc :=
        (D.actual_native_high_star_radius_reads_membership_and_its_rim_from_the_same_original_barycentric_ray
          v p.2 x.val t t0.le t1 coord).2.2.2.1.1 x.property
      have rc0 := (ρreal p.2).2.1
      let s : unitInterval := ⟨t/ρ p.2,div_nonneg t0.le rc0.le,(div_le_iff₀ rc0).2 (by simpa only [one_mul] using hc)⟩
      let a : T := (s,C p.2)
      have za : z a=p.2 := C.symm_apply_apply p.2
      have ra : r a=t := by
        change (t/ρ p.2)*ρ (z a)=t
        rw [za,div_mul_cancel₀ _ rc0.ne']
      refine ⟨a,Subtype.ext (R.sameCarrier.injective (Subtype.ext ?_))⟩
      rw [show (R.sameCarrier (F a).val).val=q a from read a,coord]
      simp only [q,za,ra]
  let P := true_high_vertex_round_disk_writer
  have Pc : Continuous P :=
    ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have Ps := true_high_vertex_round_disk_writer_covers_every_point
  let L (y : ActualAngularClosedDisk) := F (Classical.choose (Ps y))
  have LP (a : T) : L (P a)=F a :=
    (sameRay _ _).2 ((true_high_vertex_round_disk_writer_same_original_ray_or_apex _ _).1
      (Classical.choose_spec (Ps (P a))))
  have Lc : Continuous L := by
    apply (Pc.isClosedMap.isQuotientMap Pc Ps).continuous_iff.mpr
    have th : L ∘ P=F := funext LP
    rw [th]
    exact Fc
  have Lj : Injective L := by
    intro y z same
    obtain ⟨a,rfl⟩ := Ps y
    obtain ⟨b,rfl⟩ := Ps z
    exact (true_high_vertex_round_disk_writer_same_original_ray_or_apex a b).2
      ((sameRay a b).1 ((LP a).symm.trans (same.trans (LP b))))
  have Ls : Surjective L := fun y=>by
    obtain ⟨a,rfl⟩ := Fs y
    exact ⟨P a,LP a⟩
  let E := (show Continuous (Equiv.ofBijective L ⟨Lj,Ls⟩) from Lc).homeoOfEquivCompactToT2
  refine ⟨E,?_⟩
  intro y
  obtain ⟨a,rfl⟩ := Ps y
  have eya : E (P a)=F a := LP a
  rw [eya,mem_sphere_zero_iff_norm,true_high_vertex_round_disk_writer_norm]
  have metric := (ray a).2.2.2.2 (F a).property
  change r a=ρ (z a)↔g a∈D.nativeTreeCutLow∨
    ∃j≠v.val,nativeCutWeight (R:=R) (g a) j=nativeCutWeight (R:=R) (g a) v.val at metric
  rw [←metric]
  change a.1.val=1↔a.1.val*ρ (z a)=ρ (z a)
  constructor
  · intro eq
    rw [eq,one_mul]
  · intro eq
    exact mul_right_cancel₀ (ρreal (z a)).2.1.ne' (eq.trans (one_mul _).symm)

end ActualNativeAngularTreeCotree
#print axioms ActualNativeAngularTreeCotree.each_actual_high_primal_vertex_sector_is_one_native_disk_keeping_its_own_vertex_cut_and_all_whole_maximum_tie_edges
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
