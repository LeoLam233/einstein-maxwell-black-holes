import C30RSeatSpin.OriginalPhysicalEveryPointOfOneTrueAngularCircleHasItsOwnSignedNativeRadialRoomR3
import Mathlib.Topology.Order.IntermediateValue

/-! Two continuous readings of the same genuine smooth angular circle
cannot separate inside an original slab after they agree at one horizontal
parameter. Each local old radius chart reads the circle as a zero axis.
A continuous injective arc along that axis covers an open interval on the
axis, using only the real intermediate value theorem. The shared physical
horizontal coordinate identifies the point of the second arc there. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "E" => OriginalNativeAnglePlane

variable {X : Type*} [TopologicalSpace X]

private theorem same_original_single_contour_and_shared_reading_give_local_agreement
    (D : ActualOriginalNativeAngularDiscSeed X) (r : ℝ) (r₀ : 0<r) (rD : r≤D.limit)
    (a b : ℝ) (u v : ℝ→X) (read : X→ℝ)
    (uc : ContinuousOn u (Ioo a b)) (vc : ContinuousOn v (Ioo a b))
    (circle : ∀t∈Ioo a b,u t∈D.actualContour r ∧ v t∈D.actualContour r)
    (shared : ∀t∈Ioo a b,read (u t)=t ∧ read (v t)=t)
    (t : ℝ) (ht : t∈Ioo a b) (same : u t=v t) :
    u =ᶠ[𝓝 t] v := by
  let p := u t
  have pc : p∈D.actualContour r := (circle t ht).1
  obtain ⟨e,ep,_,_,written⟩ :=
    one_actual_angular_circle_has_a_signed_squared_radius_coordinate_in_its_own_native_open_room D r₀ rD p pc
  let A := D.chart.trans e
  have ps : p∈A.source :=
    ⟨(D.the_actual_native_contour_is_exactly_the_original_chart_radial_level r₀ rD).le pc |>.1,ep⟩
  have zero (q : X) (hq : q∈D.actualContour r) : (A q).1=0 := by
    change (e (D.chart q)).1=0
    rw [written]
    exact sub_eq_zero.mpr ((D.the_actual_native_contour_is_exactly_the_original_chart_radial_level r₀ rD).le hq).2
  let J := Ioo a b ∩ u ⁻¹' A.source
  have Jo : IsOpen J := uc.isOpen_inter_preimage isOpen_Ioo A.open_source
  have own : t∈J := ⟨ht,ps⟩
  obtain ⟨δ,pos,ball⟩ := Metric.isOpen_iff.mp Jo t own
  let l := t-δ/2
  let h := t+δ/2
  have lt : l<t := by dsimp [l]; linarith
  have th : t<h := by dsimp [h]; linarith
  have lh : l<h := lt.trans th
  have contains : Icc l h⊆J := by
    intro s hs
    apply ball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    dsimp [l,h] at hs
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  let f (s : ℝ) := (A (u s)).2
  have fc : ContinuousOn f (Icc l h) :=
    (A.continuousOn.comp (uc.mono (fun s hs=>(contains hs).1))
      (fun s hs=>(contains hs).2)).snd
  have inj : InjOn f (Icc l h) := by
    intro x hx y hy eq
    have ax : u x∈A.source := (contains hx).2
    have ay : u y∈A.source := (contains hy).2
    have cx := (circle x (contains hx).1).1
    have cy := (circle y (contains hy).1).1
    have P : A (u x)=A (u y) := Prod.ext ((zero _ cx).trans (zero _ cy).symm) eq
    exact ((shared x (contains hx).1).1.symm.trans (congrArg read (A.injOn ax ay P))).trans
      (shared y (contains hy).1).1
  have range : ∃ c d : ℝ,f '' Ioo l h=Ioo c d ∧ f t∈Ioo c d := by
    have T : t∈Icc l h := ⟨lt.le,th.le⟩
    have L : l∈Icc l h := ⟨le_rfl,lh.le⟩
    have H : h∈Icc l h := ⟨lh.le,le_rfl⟩
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' lh.le fc inj with inc|dec
    · exact ⟨f l,f h,fc.image_Ioo_of_strictMonoOn lh.le inc,inc L T lt,inc T H th⟩
    · exact ⟨f h,f l,fc.image_Ioo_of_strictAntiOn lh.le dec,dec T H th,dec L T lt⟩
  obtain ⟨c,d,image,mid⟩ := range
  let O := A.source ∩ A ⁻¹' ((univ : Set ℝ) ×ˢ Ioo c d)
  have Oo : IsOpen O := A.continuousOn.isOpen_inter_preimage A.open_source (isOpen_univ.prod isOpen_Ioo)
  have hom : v t∈O := same ▸ (show u t∈O from ⟨ps,mem_univ _,mid⟩)
  have vn : ∀ᶠ s in 𝓝 t,v s∈O :=
    (vc.continuousAt (isOpen_Ioo.mem_nhds ht)) (Oo.mem_nhds hom)
  have time : ∀ᶠ s in 𝓝 t,s∈Ioo a b := isOpen_Ioo.mem_nhds ht
  filter_upwards [vn,time] with s hs sj
  obtain ⟨x,hx,eq⟩ : (A (v s)).2∈f '' Ioo l h := image.symm ▸ hs.2.2
  have xw := contains (Ioo_subset_Icc_self hx)
  have P : A (u x)=A (v s) := Prod.ext
    ((zero _ (circle x xw.1).1).trans (zero _ (circle s sj).2).symm) eq
  have pv : u x=v s := A.injOn xw.2 hs.1 P
  have index : x=s :=
    (((shared x xw.1).1).symm.trans (congrArg read pv)).trans (shared s sj).2
  exact index ▸ pv

theorem the_same_genuine_original_contour_cannot_give_two_distinct_horizontal_graphs_on_a_slab_after_one_agreement
    [T2Space X] (D : ActualOriginalNativeAngularDiscSeed X) (r : ℝ)
    (r₀ : 0<r) (rD : r≤D.limit) (a b : ℝ) (u v : ℝ→X) (read : X→ℝ)
    (uc : ContinuousOn u (Ioo a b)) (vc : ContinuousOn v (Ioo a b))
    (circle : ∀t∈Ioo a b,u t∈D.actualContour r ∧ v t∈D.actualContour r)
    (shared : ∀t∈Ioo a b,read (u t)=t ∧ read (v t)=t)
    (meet : ∃t∈Ioo a b,u t=v t) :
    ∀ t∈Ioo a b,u t=v t := by
  let J := Ioo a b
  let f (t : J) := u t.val
  let g (t : J) := v t.val
  have fc : Continuous f := continuousOn_iff_continuous_domRestrict.mp uc
  have gc : Continuous g := continuousOn_iff_continuous_domRestrict.mp vc
  let S : Set J := {t | f t=g t}
  have close : IsClosed S := isClosed_eq fc gc
  have opens : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have germ := same_original_single_contour_and_shared_reading_give_local_agreement
      D r r₀ rD a b u v read uc vc circle shared t.val t.property ht
    exact continuous_subtype_val.continuousAt.tendsto.eventually germ
  obtain ⟨t,ht,eq⟩ := meet
  letI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have all : S=univ := IsClopen.eq_univ ⟨close,opens⟩ ⟨⟨t,ht⟩,eq⟩
  intro y hy
  exact (show (⟨y,hy⟩ : J)∈S from all.symm ▸ mem_univ _)

#print axioms the_same_genuine_original_contour_cannot_give_two_distinct_horizontal_graphs_on_a_slab_after_one_agreement
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

