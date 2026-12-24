import TOD2_REALIZATION_KN_ACTUAL_GLOBAL_AXIAL_ROTATION
import TOD2_REALIZATION_KN_ACTUAL_SIGNED_BL_TRANSITION_R3
import TOD2_REALIZATION_ORIGINAL_OPEN_COLLAR_GLUING_HAUSDORFF_R7

/-! The exterior overlap of the original signed collar is an actual open
partial homeomorphism on the complete sphere (no polar punctures). Values
of a partial map away from its domain are irrelevant to the glue. -/
namespace EMClassification.KNConverse
open Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev KNExteriorCarrier (P : Parameters) :=
  ℝ × Set.Ioi (outer P) × KNUnitDirection

abbrev KNSignedCollarCarrier (lo hi : ℝ) :=
  ℝ × Set.Ioo lo hi × KNUnitDirection

theorem kn_outer_clock_and_azimuth_continuousOn (P : Parameters) :
    ContinuousOn (originalKNExteriorClockCorrection P) (Set.Ioi (outer P)) ∧
      ContinuousOn (originalKNExteriorAzimuthCorrection P) (Set.Ioi (outer P)) := by
  constructor
  · intro r hr
    exact (kn_actual_clock_correction_has_original_derivative P r hr).continuousAt.continuousWithinAt
  · intro r hr
    exact (kn_actual_azimuth_correction_has_original_derivative P r hr).continuousAt.continuousWithinAt

def knSignedCollarToExterior (P : Parameters) (s lo hi : ℝ)
    (c : KNSignedCollarCarrier lo hi) : KNExteriorCarrier P := by
  let r := c.2.1.val
  let R := originalKNExteriorClockCorrection P r
  let S := originalKNExteriorAzimuthCorrection P r
  have p : outer P+(1:ℝ)∈Set.Ioi (outer P) := by
    change outer P<outer P+(1:ℝ)
    exact lt_add_of_pos_right _ zero_lt_one
  exact (c.1-s*R,
    if h : outer P<r then ⟨r,h⟩ else ⟨outer P+1,p⟩,
    knRotateUnitDirection (-s*S) c.2.2)

def knExteriorToSignedCollar (P : Parameters) (s lo hi : ℝ)
    (hl : lo<outer P) (hh : outer P<hi) (x : KNExteriorCarrier P) :
    KNSignedCollarCarrier lo hi := by
  let r := x.2.1.val
  let R := originalKNExteriorClockCorrection P r
  let S := originalKNExteriorAzimuthCorrection P r
  exact (x.1+s*R,
    if h : r<hi then ⟨r,hl.trans x.2.1.property,h⟩ else ⟨outer P,hl,hh⟩,
    knRotateUnitDirection (s*S) x.2.2)

private theorem continuous_original_collar_prod_three
    {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    (g:X→Y×Z×W) (A:Continuous (fun x=>(g x).1))
    (B:Continuous (fun x=>(g x).2.1)) (C:Continuous (fun x=>(g x).2.2)) : Continuous g := by
  have H : Continuous (fun x=>((g x).1,(g x).2.1,(g x).2.2)) := A.prodMk (B.prodMk C)
  have E : (fun x=>((g x).1,(g x).2.1,(g x).2.2))=g := by
    funext x
    rcases g x with ⟨a,b,c⟩
    rfl
  rw [E] at H
  exact H

private theorem continuous_collar_rotation_precomposed
    {X : Type*} [TopologicalSpace X] (a:X→ℝ) (b:X→KNUnitDirection)
    (A:Continuous a) (B:Continuous b) : Continuous (fun x=>knRotateUnitDirection (a x) (b x)) :=
  kn_actual_unit_direction_rotation_continuous.comp (A.prodMk B)

def knOriginalSphericalCollarTransition (P : Parameters) (s lo hi : ℝ)
    (hl : lo<outer P) (hh : outer P<hi) :
    OpenPartialHomeomorph (KNSignedCollarCarrier lo hi) (KNExteriorCarrier P) := by
  let Cr := fun c : KNSignedCollarCarrier lo hi => c.2.1.val
  let Xr := fun x : KNExteriorCarrier P => x.2.1.val
  let U : Set (KNSignedCollarCarrier lo hi) := {c | outer P < Cr c}
  let V : Set (KNExteriorCarrier P) := {x | Xr x < hi}
  let F := knSignedCollarToExterior P s lo hi
  let G := knExteriorToSignedCollar P s lo hi hl hh
  have cC : Continuous Cr := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have cX : Continuous Xr := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have Fr (c : KNSignedCollarCarrier lo hi) (h : c∈U) : Xr (F c)=Cr c := by
    change outer P<c.2.1.val at h
    simp [Xr,F,knSignedCollarToExterior,h,Cr]
  have Gr (x : KNExteriorCarrier P) (h : x∈V) : Cr (G x)=Xr x := by
    change x.2.1.val<hi at h
    simp [Cr,G,knExteriorToSignedCollar,h,Xr]
  have Fu (c : KNSignedCollarCarrier lo hi) (h : c∈U) : F c∈V := by
    change Xr (F c)<hi
    rw [Fr c h]
    exact c.2.1.property.2
  have Gv (x : KNExteriorCarrier P) (h : x∈V) : G x∈U := by
    change outer P<Cr (G x)
    rw [Gr x h]
    exact x.2.1.property
  have Ft (c) : (F c).1=c.1-s*originalKNExteriorClockCorrection P (Cr c) := rfl
  have Gt (x) : (G x).1=x.1+s*originalKNExteriorClockCorrection P (Xr x) := rfl
  have Fn (c) : (F c).2.2=knRotateUnitDirection
    (-s*originalKNExteriorAzimuthCorrection P (Cr c)) c.2.2 := rfl
  have Gn (x) : (G x).2.2=knRotateUnitDirection
    (s*originalKNExteriorAzimuthCorrection P (Xr x)) x.2.2 := rfl
  have invL (c : KNSignedCollarCarrier lo hi) (h : c∈U) : G (F c)=c := by
    apply Prod.ext
    · rw [Gt,Ft,Fr c h]
      ring
    · apply Prod.ext
      · apply Subtype.ext
        change Cr (G (F c))=Cr c
        rw [Gr _ (Fu c h),Fr c h]
      · rw [Gn,Fn,Fr c h,kn_actual_unit_direction_rotation_add]
        rw [show s*originalKNExteriorAzimuthCorrection P (Cr c)+
          -s*originalKNExteriorAzimuthCorrection P (Cr c)=0 by ring]
        exact kn_actual_unit_direction_rotation_zero c.2.2
  have invR (x : KNExteriorCarrier P) (h : x∈V) : F (G x)=x := by
    apply Prod.ext
    · rw [Ft,Gt,Gr x h]
      ring
    · apply Prod.ext
      · apply Subtype.ext
        change Xr (F (G x))=Xr x
        rw [Fr _ (Gv x h),Gr x h]
      · rw [Fn,Gn,Gr x h,kn_actual_unit_direction_rotation_add]
        rw [show -s*originalKNExteriorAzimuthCorrection P (Xr x)+
          s*originalKNExteriorAzimuthCorrection P (Xr x)=0 by ring]
        exact kn_actual_unit_direction_rotation_zero x.2.2
  refine
    { toPartialEquiv :=
        { toFun := F, invFun := G, source := U, target := V
          map_source' := Fu, map_target' := Gv, left_inv' := invL, right_inv' := invR }
      open_source := isOpen_lt continuous_const cC
      open_target := isOpen_lt cX continuous_const
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · rw [continuousOn_iff_continuous_domRestrict]
    have Ch : Continuous (fun c : U => Cr c.val) := cC.comp continuous_subtype_val
    have CR : Continuous (fun c : U => originalKNExteriorClockCorrection P (Cr c.val)) :=
      continuousOn_iff_continuous_domRestrict.mp
        (kn_outer_clock_and_azimuth_continuousOn P).1 |>.comp (Ch.subtype_mk fun c => c.property)
    have CS : Continuous (fun c : U => originalKNExteriorAzimuthCorrection P (Cr c.val)) :=
      continuousOn_iff_continuous_domRestrict.mp
        (kn_outer_clock_and_azimuth_continuousOn P).2 |>.comp (Ch.subtype_mk fun c => c.property)
    have T : Continuous (fun c : U => (F c.val).1) := by
      simp only [Ft]
      exact (continuous_fst.comp continuous_subtype_val).sub (continuous_const.mul CR)
    have R : Continuous (fun c : U => (F c.val).2.1) := by
      have E : (fun c : U => (F c.val).2.1)=(fun c : U => (⟨Cr c.val,c.property⟩ : Set.Ioi (outer P))) := by
        funext c
        exact Subtype.ext (Fr c.val c.property)
      rw [E]
      exact Ch.subtype_mk _
    have N : Continuous (fun c : U => (F c.val).2.2) := by
      simp only [Fn]
      have N0 : Continuous (fun c : U => c.val.2.2) := by
        have c0 : Continuous (fun c : KNSignedCollarCarrier lo hi => c.2.2) :=
          continuous_snd.comp (continuous_snd : Continuous (Prod.snd : KNSignedCollarCarrier lo hi → Set.Ioo lo hi × KNUnitDirection))
        exact c0.comp continuous_subtype_val
      exact continuous_collar_rotation_precomposed _ _ (continuous_const.mul CS) N0
    change Continuous (fun c : U => F c.val)
    exact continuous_original_collar_prod_three (fun c : U => F c.val) T R N
  · rw [continuousOn_iff_continuous_domRestrict]
    have Ch : Continuous (fun x : V => Xr x.val) := cX.comp continuous_subtype_val
    have CR : Continuous (fun x : V => originalKNExteriorClockCorrection P (Xr x.val)) :=
      continuousOn_iff_continuous_domRestrict.mp
        (kn_outer_clock_and_azimuth_continuousOn P).1 |>.comp (Ch.subtype_mk fun x => x.val.2.1.property)
    have CS : Continuous (fun x : V => originalKNExteriorAzimuthCorrection P (Xr x.val)) :=
      continuousOn_iff_continuous_domRestrict.mp
        (kn_outer_clock_and_azimuth_continuousOn P).2 |>.comp (Ch.subtype_mk fun x => x.val.2.1.property)
    have T : Continuous (fun x : V => (G x.val).1) := by
      simp only [Gt]
      exact (continuous_fst.comp continuous_subtype_val).add (continuous_const.mul CR)
    have R : Continuous (fun x : V => (G x.val).2.1) := by
      have E : (fun x : V => (G x.val).2.1)=(fun x : V =>
          (⟨Xr x.val,hl.trans x.val.2.1.property,x.property⟩ : Set.Ioo lo hi)) := by
        funext x
        exact Subtype.ext (Gr x.val x.property)
      rw [E]
      exact Ch.subtype_mk _
    have N : Continuous (fun x : V => (G x.val).2.2) := by
      simp only [Gn]
      have N0 : Continuous (fun x : V => x.val.2.2) := by
        have c0 : Continuous (fun x : KNExteriorCarrier P => x.2.2) :=
          continuous_snd.comp (continuous_snd : Continuous (Prod.snd : KNExteriorCarrier P → Set.Ioi (outer P) × KNUnitDirection))
        exact c0.comp continuous_subtype_val
      exact continuous_collar_rotation_precomposed _ _ (continuous_const.mul CS) N0
    change Continuous (fun x : V => G x.val)
    exact continuous_original_collar_prod_three (fun x : V => G x.val) T R N

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_outer_clock_and_azimuth_continuousOn
#print axioms EMClassification.KNConverse.knOriginalSphericalCollarTransition
