import C30RSeatSpin.OriginalPhysicalTheSameNativeTreeCotreeCutHasItsActualThreeQuarterLevelAndOnlyItsOwnPhysicalEdgeContactsR2
import C30RSeatSpin.OriginalPhysicalTwoTrueClosedAngularDisksWithTheirSameRimRecognizeTheSameCarrierAsTheTopologicalSphereR5
import Mathlib.Analysis.Convex.GaugeRescale

/-! Below the same physical three-quarter cut a triangle is an honest
bounded convex planar body. Its rim is exactly the union of the equal
level and the original triangle-edge contacts. The body and its native
writer use the literal barycentric coordinates of the same carrier. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology Bornology
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
universe u
variable {X K : Type u} [TopologicalSpace X]
variable {R : ActualOriginalAngularFiniteSimplicialRealization K X}
namespace ActualNativeAngularTreeCotree
variable (D : ActualNativeAngularTreeCotree R)

def nativeFaceCutCoordinate (a b c : K) (z : ℂ) (i : K) : ℝ := by
  classical
  exact if i=a then z.re else if i=b then z.im else if i=c then 1-z.re-z.im else 0

def nativeFaceCutInequalityIndex := Fin 3 ⊕ (K ⊕ ↥(D.primal : Set R.RealUnorientedEdge))

def nativeFaceCutInequality (a b c : K) :
    D.nativeFaceCutInequalityIndex → ℂ → ℝ
  | .inl i => fun z=>if i=0 then -z.re else if i=1 then -z.im else z.re+z.im-1
  | .inr (.inl i) => fun z=>nativeFaceCutCoordinate a b c z i-(3:ℝ)/4
  | .inr (.inr e) => fun z=>
    nativeFaceCutCoordinate a b c z (D.vertexStart e.val).val +
      nativeFaceCutCoordinate a b c z (D.vertexFinish e.val).val-(3:ℝ)/4

def nativeFaceCutPlanarBody (a b c : K) : Set ℂ :=
  {z | ∀ j,D.nativeFaceCutInequality a b c j z≤0}

omit D in
theorem native_face_coordinate_is_continuous (a b c i : K) :
    Continuous (fun z=>nativeFaceCutCoordinate a b c z i) := by
  classical
  unfold nativeFaceCutCoordinate
  split_ifs <;> fun_prop

omit D in
private theorem native_face_coordinate_is_affine (a b c i : K) (z w : ℂ)
    (s t : ℝ) (total : s+t=1) :
    nativeFaceCutCoordinate a b c (s•z+t•w) i=
      s*nativeFaceCutCoordinate a b c z i+t*nativeFaceCutCoordinate a b c w i := by
  classical
  unfold nativeFaceCutCoordinate
  split_ifs <;> (try simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im])
  · ring
  · ring
  · linear_combination -total
  · ring

private theorem native_face_inequality_is_continuous (a b c : K) (j : D.nativeFaceCutInequalityIndex) :
    Continuous (D.nativeFaceCutInequality a b c j) := by
  rcases j with j|j
  · simp only [nativeFaceCutInequality]
    split_ifs <;> fun_prop
  · rcases j with i|e
    · exact (native_face_coordinate_is_continuous a b c i).sub continuous_const
    · exact ((native_face_coordinate_is_continuous a b c _).add
        (native_face_coordinate_is_continuous a b c _)).sub continuous_const

private theorem native_face_inequality_is_affine (a b c : K) (j : D.nativeFaceCutInequalityIndex)
    (z w : ℂ) (s t : ℝ) (total : s+t=1) :
    D.nativeFaceCutInequality a b c j (s•z+t•w)=
    s*D.nativeFaceCutInequality a b c j z+t*D.nativeFaceCutInequality a b c j w := by
  rcases j with j|j
  · simp only [nativeFaceCutInequality]
    split_ifs <;> (try simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im])
    · ring
    · ring
    · linear_combination total
  · rcases j with i|e
    · simp only [nativeFaceCutInequality,native_face_coordinate_is_affine _ _ _ _ _ _ _ _ total]
      linear_combination (3:ℝ)/4*total
    · simp only [nativeFaceCutInequality,native_face_coordinate_is_affine _ _ _ _ _ _ _ _ total]
      linear_combination (3:ℝ)/4*total

theorem native_face_body_mem (a b c : K) (z : ℂ) :
    z∈D.nativeFaceCutPlanarBody a b c ↔
      (0≤z.re ∧ 0≤z.im ∧ 0≤1-z.re-z.im) ∧
      (∀ i,nativeFaceCutCoordinate a b c z i≤(3:ℝ)/4) ∧
      ∀ e : ↥(D.primal : Set R.RealUnorientedEdge),
        nativeFaceCutCoordinate a b c z (D.vertexStart e.val).val+
          nativeFaceCutCoordinate a b c z (D.vertexFinish e.val).val≤(3:ℝ)/4 := by
  constructor
  · intro h
    have a0 : -z.re≤0 := h (.inl 0)
    have b0 : -z.im≤0 := h (.inl 1)
    have c0 : z.re+z.im-1≤0 := h (.inl 2)
    exact ⟨⟨by linarith,by linarith,by linarith⟩,fun i=>by
      have p := h (.inr (.inl i))
      simp only [nativeFaceCutInequality] at p
      linarith only [p],fun e=>by
      have p := h (.inr (.inr e))
      simp only [nativeFaceCutInequality] at p
      linarith only [p]⟩
  · rintro ⟨⟨p,q,r⟩,all,edges⟩ j
    rcases j with j|j
    · fin_cases j <;> simp only [nativeFaceCutInequality] <;> norm_num <;> linarith only [p,q,r]
    · rcases j with i|e
      · simp only [nativeFaceCutInequality]
        linarith only [all i]
      · simp only [nativeFaceCutInequality]
        linarith only [edges e]

private theorem native_face_centre_pays_every_inequality_strictly (a b c : K) :
    ∀ j,D.nativeFaceCutInequality a b c j ⟨1/3,1/3⟩<0 := by
  classical
  have weight (i : K) : nativeFaceCutCoordinate a b c ⟨1/3,1/3⟩ i≤(1:ℝ)/3 := by
    unfold nativeFaceCutCoordinate
    split_ifs <;> norm_num
  intro j
  rcases j with j|j
  · fin_cases j <;> norm_num [nativeFaceCutInequality]
  · rcases j with i|e
    · simp only [nativeFaceCutInequality]
      linarith only [weight i]
    · simp only [nativeFaceCutInequality]
      linarith only [weight (D.vertexStart e.val).val,weight (D.vertexFinish e.val).val]

private theorem native_face_closed_and_its_actual_frontier_reads_the_active_inequalities (a b c : K) :
    let B := D.nativeFaceCutPlanarBody a b c
    IsClosed B ∧ Convex ℝ B ∧ (interior B).Nonempty ∧ IsBounded B ∧
      ∀ z,z∈frontier B↔z∈B ∧ ∃j,D.nativeFaceCutInequality a b c j z=0 := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Finite ↥(D.primal : Set R.RealUnorientedEdge) := D.primal.finite_toSet
  letI : Finite D.nativeFaceCutInequalityIndex := by
    unfold nativeFaceCutInequalityIndex
    infer_instance
  let B := D.nativeFaceCutPlanarBody a b c
  let f := D.nativeFaceCutInequality a b c
  let O : Set ℂ := {z | ∀ j,f j z<0}
  let center : ℂ := ⟨1/3,1/3⟩
  have Oopen : IsOpen O := by
    rw [show O=⋂j,{z : ℂ | f j z<0} by ext z; simp [O]]
    exact isOpen_iInter_of_finite (fun j=>isOpen_lt (D.native_face_inequality_is_continuous a b c j) continuous_const)
  have Oin : O⊆B := fun _ h j=>(h j).le
  have Oint : O⊆interior B := interior_maximal Oin Oopen
  have oc : center∈O := D.native_face_centre_pays_every_inequality_strictly a b c
  have closedB : IsClosed B := by
    rw [show B=⋂j,{z : ℂ | f j z≤0} by ext z; simp [B,nativeFaceCutPlanarBody,f]]
    exact isClosed_iInter (fun j=>isClosed_le (D.native_face_inequality_is_continuous a b c j) continuous_const)
  have convexB : Convex ℝ B := by
    intro x hx y hy s t hs ht sum j
    change f j (s•x+t•y)≤0
    have affine : f j (s•x+t•y)=s*f j x+t*f j y :=
      D.native_face_inequality_is_affine a b c j x y s t sum
    rw [affine]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs (hx j)) (mul_nonpos_of_nonneg_of_nonpos ht (hy j))
  have boundedB : IsBounded B := by
    apply (isBounded_closedBall (x:=(0:ℂ)) (r:=1)).subset
    intro z hz
    have t := ((D.native_face_body_mem a b c z).1 hz).1
    rw [mem_closedBall,dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (by
      rw [abs_of_nonneg t.1,abs_of_nonneg t.2.1]
      linarith only [t.2.2])
  refine ⟨closedB,convexB,⟨center,Oint oc⟩,boundedB,?_⟩
  intro z
  rw [frontier,closedB.closure_eq]
  constructor
  · rintro ⟨hz,off⟩
    refine ⟨hz,?_⟩
    by_contra! no
    exact off (Oint (show z∈O from fun j=>lt_of_le_of_ne (hz j) (no j)))
  · rintro ⟨hz,j,sat⟩
    refine ⟨hz,?_⟩
    intro interiorZ
    let ray (r : ℝ) := (1-r)•center+r•z
    have rc : Continuous ray := by dsimp [ray]; fun_prop
    have re : ray 1=z := by simp [ray]
    obtain ⟨ε,hε,near⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_interior.preimage rc).mem_nhds (show ray 1∈interior B from re.symm ▸ interiorZ))
    let t := 1+ε/2
    have here : t∈ball (1:ℝ) ε := by
      rw [mem_ball,Real.dist_eq,abs_lt]
      dsimp [t]
      constructor <;> linarith only [hε]
    have applied : ray t∈B := interior_subset (near here)
    have val : f j (ray t)=(1-t)*f j center+t*f j z :=
      D.native_face_inequality_is_affine a b c j center z (1-t) t (by ring)
    have neg : 1-t<0 := by dsimp [t]; linarith only [hε]
    have contradiction : 0<f j (ray t) := by
      rw [val,show f j z=0 from sat,mul_zero,add_zero]
      exact mul_pos_of_neg_of_neg neg (oc j)
    exact (not_lt_of_ge (applied j)) contradiction

theorem the_actual_convex_low_face_body_is_a_closed_disk_with_exact_active_constraint_rim
    (a b c : K) :
    ∃ e : ActualAngularClosedDisk≃ₜ D.nativeFaceCutPlanarBody a b c,
      ∀ z : ActualAngularClosedDisk,z.val∈ActualAngularDiskRim↔
        ∃j,D.nativeFaceCutInequality a b c j (e z).val=0 := by
  let B := D.nativeFaceCutPlanarBody a b c
  obtain ⟨closed,convex,ni,bb,face⟩ := D.native_face_closed_and_its_actual_frontier_reads_the_active_inequalities a b c
  obtain ⟨h,_,maps,rim⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall convex ni bb
  change h '' closure B=ActualAngularClosedDisk at maps
  rw [closed.closure_eq] at maps
  have onto (z : ActualAngularClosedDisk) : h.symm z.val∈B := by
    have hit : z.val∈h '' B := maps.symm ▸ z.property
    obtain ⟨w,hw,eq⟩ := hit
    exact (h.injective (eq.trans (h.apply_symm_apply _).symm)) ▸ hw
  let e : ActualAngularClosedDisk≃ₜ B := {
    toFun := fun z=>⟨h.symm z.val,onto z⟩
    invFun := fun w=>⟨h w.val,maps ▸ mem_image_of_mem h w.property⟩
    left_inv := fun z=>Subtype.ext (h.apply_symm_apply z.val)
    right_inv := fun w=>Subtype.ext (h.symm_apply_apply w.val)
    continuous_toFun := (h.symm.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (h.continuous.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨e,fun z=>?_⟩
  have eq : z.val∈ActualAngularDiskRim↔h.symm z.val∈frontier B := by
    change z.val∈sphere (0:ℂ) 1↔h.symm z.val∈frontier B
    rw [←rim]
    constructor
    · rintro ⟨x,hx,eq⟩
      rwa [←eq,h.symm_apply_apply]
    · intro hz
      exact ⟨h.symm z.val,hz,h.apply_symm_apply z.val⟩
  change z.val∈ActualAngularDiskRim↔∃j,D.nativeFaceCutInequality a b c j (h.symm z.val)=0
  rw [eq,face]
  exact ⟨And.right,fun k=>⟨onto z,k⟩⟩

end ActualNativeAngularTreeCotree
#print axioms ActualNativeAngularTreeCotree.the_actual_convex_low_face_body_is_a_closed_disk_with_exact_active_constraint_rim
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
