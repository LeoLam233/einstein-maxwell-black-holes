import C30RSeatSpin.OriginalPhysicalTheSameCompactAngularCarrierHasOneFiniteNativeDiscCoverWithOnlyTransverseDoubleContourCrossingsR2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Every contour of the finite native angular network is the whole
original physical chart circle, not a proper arc. The complement of the
actual contours is open; every connected component and its closure stay
in a genuine original planar chart (indeed in one of the same closed
discs). Nothing here declares that those planar pieces are already discs. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Metric
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X]

namespace ActualOriginalNativeAngularDiscSeed
variable (D : ActualOriginalNativeAngularDiscSeed X)

theorem realCircleColumn_covers_its_exact_original_cartesian_circle
    {r : ℝ} (rp : 0<r) {y : OriginalNativeAnglePlane}
    (radial : originalAngularDiscRadiusSq (D.chart D.center) y=r^2) :
    ∃ t∈Icc (0:ℝ) (2*Real.pi),D.realCircleColumn r t=y := by
  let c := D.chart D.center
  let z : ℂ := ⟨y.1-c.1,y.2-c.2⟩
  have sq : ‖z‖^2=r^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simpa only [originalAngularDiscRadiusSq,pow_two] using radial
  have norm : ‖z‖=r :=
    le_antisymm ((sq_le_sq₀ (norm_nonneg _) rp.le).1 sq.le) ((sq_le_sq₀ rp.le (norm_nonneg _)).1 sq.ge)
  let t := if 0≤z.arg then z.arg else z.arg+2*Real.pi
  have tI : t∈Icc (0:ℝ) (2*Real.pi) := by
    unfold t
    split_ifs with h
    · exact ⟨h,(Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩
    · have lt := lt_of_not_ge h
      exact ⟨by linarith [Complex.neg_pi_lt_arg z,Real.pi_pos],by linarith⟩
  have cs : Real.cos t=Real.cos z.arg := by
    unfold t
    split_ifs
    · rfl
    · exact Real.cos_add_two_pi _
  have sn : Real.sin t=Real.sin z.arg := by
    unfold t
    split_ifs
    · rfl
    · exact Real.sin_add_two_pi _
  have x := Complex.norm_mul_cos_arg z
  have w := Complex.norm_mul_sin_arg z
  rw [norm,←cs] at x
  rw [norm,←sn] at w
  refine ⟨t,tI,Prod.ext ?_ ?_⟩
  · change c.1+r*Real.cos t=y.1
    change r*Real.cos t=y.1-c.1 at x
    linarith
  · change c.2+r*Real.sin t=y.2
    change r*Real.sin t=y.2-c.2 at w
    linarith

theorem the_actual_native_contour_is_exactly_the_original_chart_radial_level
    {r : ℝ} (rp : 0<r) (rh : r≤D.limit) :
    D.actualContour r={x | x∈D.chart.source ∧
      originalAngularDiscRadiusSq (D.chart D.center) (D.chart x)=r^2} := by
  ext x
  constructor
  · rintro ⟨t,_,rfl⟩
    exact ⟨(D.same_real_circle_stays_in_its_chart_and_reads_its_native_columns rp.le rh t).1,
      D.each_true_circle_point_reads_the_same_squared_radial_coordinate rp.le rh t⟩
  · intro h
    obtain ⟨t,tI,write⟩ := D.realCircleColumn_covers_its_exact_original_cartesian_circle rp h.2
    refine ⟨t,tI,?_⟩
    change D.chart.symm (D.realCircleColumn r t)=x
    rw [write,D.chart.left_inv h.1]

theorem the_actual_closed_native_disc_is_its_own_open_disc_and_its_exact_circle
    {r : ℝ} (rp : 0<r) (rh : r≤D.limit) :
    D.actualClosedDisc r=D.actualOpenDisc r∪D.actualContour r := by
  have level := D.the_actual_native_contour_is_exactly_the_original_chart_radial_level rp rh
  rw [level]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change originalAngularDiscRadiusSq (D.chart D.center) y≤r^2 at hy
    have h : y∈D.chart.target := D.fits y (hy.trans ((sq_le_sq₀ rp.le (rp.le.trans rh)).2 rh))
    rcases lt_or_eq_of_le hy with less|eq
    · exact Or.inl ⟨D.chart.map_target h,by
        change originalAngularDiscRadiusSq (D.chart D.center) (D.chart (D.chart.symm y))<r^2
        rwa [D.chart.right_inv h]⟩
    · exact Or.inr ⟨D.chart.map_target h,by rwa [D.chart.right_inv h]⟩
  · rintro (openPart|circlePart)
    · have less : originalAngularDiscRadiusSq (D.chart D.center) (D.chart x)<r^2 := openPart.2
      exact ⟨D.chart x,less.le,D.chart.left_inv openPart.1⟩
    · exact ⟨D.chart x,circlePart.2.le,D.chart.left_inv circlePart.1⟩

end ActualOriginalNativeAngularDiscSeed

def originalActualAngularContourComplement
    (P : Finset X) (D : X→ActualOriginalNativeAngularDiscSeed X) (r : X→ℝ) : Set X :=
  (⋃ i:↥P,(D i.val).actualContour (r i.val))ᶜ

theorem every_connected_complementary_piece_of_the_original_contour_network_and_its_closure_stay_in_one_actual_planar_chart
    [T2Space X] [LocallyConnectedSpace X]
    (P : Finset X) (D : X→ActualOriginalNativeAngularDiscSeed X) (r : X→ℝ)
    (bounds : ∀ i∈P,0<r i ∧ r i≤(D i).limit)
    (cover : ∀ x,∃ i∈P,x∈(D i).actualOpenDisc (r i))
    (x : X) (hx : x∈originalActualAngularContourComplement P D r) :
    let F := connectedComponentIn (originalActualAngularContourComplement P D r) x
    IsOpen F ∧
      ∃ i∈P,F⊆(D i).actualOpenDisc (r i) ∧
        closure F⊆(D i).actualClosedDisc (r i) ∧
        IsCompact (closure F) ∧ closure F⊆(D i).chart.source := by
  classical
  let U := originalActualAngularContourComplement P D r
  let F := connectedComponentIn U x
  have closed : IsClosed (⋃ i:↥P,(D i.val).actualContour (r i.val)) :=
    isClosed_iUnion_of_finite (fun i : ↥P=>((D i.val).true_real_circle_is_continuous_and_its_actual_set_is_compact
        (bounds i.val i.property).1.le (bounds i.val i.property).2).2.isClosed)
  have openU : IsOpen U := closed.isOpen_compl
  obtain ⟨i,hi,xi⟩ := cover x
  let A := (D i).actualOpenDisc (r i)
  let C := (D i).actualClosedDisc (r i)
  have Ec := (D i).the_actual_closed_native_disc_is_its_own_open_disc_and_its_exact_circle
    (bounds i hi).1 (bounds i hi).2
  have ac : A⊆C := by
    intro y hy
    change y∈(D i).actualClosedDisc (r i)
    rw [Ec]
    exact Or.inl hy
  have Fc : F⊆A∪Cᶜ := by
    intro q hq
    by_cases h : q∈C
    · have h' : q∈A ∪ (D i).actualContour (r i) := by
        change q∈(D i).actualClosedDisc (r i) at h
        rwa [Ec] at h
      rcases h' with m|m
      · exact Or.inl m
      · have e : q∈U := connectedComponentIn_subset U x hq
        exact (e (mem_iUnion.mpr ⟨⟨i,hi⟩,m⟩)).elim
    · exact Or.inr h
  have compact := (D i).actualClosedDisc_compact (bounds i hi).1.le (bounds i hi).2
  have dis : Disjoint A Cᶜ := Set.disjoint_left.mpr (fun _ h n=>n (ac h))
  have stay : F⊆A := isPreconnected_connectedComponentIn.subset_left_of_subset_union
    ((D i).actualOpenDisc_isOpen _) compact.isClosed.isOpen_compl dis Fc
    ⟨x,mem_connectedComponentIn hx,xi⟩
  have endC : closure F⊆C := closure_minimal (stay.trans ac) compact.isClosed
  have fitC : C⊆(D i).chart.source := by
    rintro q ⟨y,hy,rfl⟩
    exact (D i).chart.map_target ((D i).fits _ (hy.trans ((sq_le_sq₀ (bounds i hi).1.le
      ((bounds i hi).1.le.trans (bounds i hi).2)).2 (bounds i hi).2)))
  exact ⟨openU.connectedComponentIn,i,hi,stay,endC,compact.of_isClosed_subset isClosed_closure endC,endC.trans fitC⟩

#print axioms ActualOriginalNativeAngularDiscSeed.the_actual_native_contour_is_exactly_the_original_chart_radial_level
#print axioms every_connected_complementary_piece_of_the_original_contour_network_and_its_closure_stay_in_one_actual_planar_chart
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

