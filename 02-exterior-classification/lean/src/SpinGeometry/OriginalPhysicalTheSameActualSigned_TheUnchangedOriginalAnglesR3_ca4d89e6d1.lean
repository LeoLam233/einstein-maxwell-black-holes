import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The finite seam is crossed in its own true signed normal coordinate,
never by differentiating a topological angular identification. Each point
of the widened positive room moves along its original angle from r to
max(r,1/4); outside the genuine collar footprint the homotopy is the
identity. This suffices for the actual native singular obstruction. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

private abbrev C30RTrueSignedBand := Ioo (-(1/2:ℝ)) (1/2:ℝ)

private def actualSignedBandInwardNormal (t : unitInterval) (r : C30RTrueSignedBand) :
    C30RTrueSignedBand := by
  have cap : max r.val (1/4:ℝ)∈Ioo (-(1/2:ℝ)) (1/2:ℝ) :=
    ⟨r.property.1.trans_le (le_max_left _ _),max_lt r.property.2 (by norm_num)⟩
  refine ⟨(1-t.val)*r.val+t.val*max r.val (1/4:ℝ),?_⟩
  exact (convex_Ioo (𝕜 := ℝ) (-(1/2:ℝ)) (1/2:ℝ)) r.property cap (sub_nonneg.mpr t.property.2) t.property.1
    (sub_add_cancel (1:ℝ) t.val)

private theorem actual_signed_band_inward_normal_is_continuous :
    Continuous (fun p : unitInterval×C30RTrueSignedBand=>actualSignedBandInwardNormal p.1 p.2) := by
  let t : unitInterval×C30RTrueSignedBand→ℝ := fun x=>x.1.val
  let r : unitInterval×C30RTrueSignedBand→ℝ := fun x=>x.2.val
  have ct : Continuous t := continuous_subtype_val.comp continuous_fst
  have cr : Continuous r := continuous_subtype_val.comp continuous_snd
  exact ((((continuous_const.sub ct).mul cr).add
    (ct.mul (cr.max continuous_const))).subtype_mk _)

private theorem actual_signed_band_normal_inward_starts_at_same_radius (r : C30RTrueSignedBand) :
    actualSignedBandInwardNormal 0 r=r := by
  apply Subtype.ext
  change (1-(0:ℝ))*r.val+0*max r.val (1/4)=r.val
  ring

private theorem actual_signed_band_normal_inward_keeps_every_true_radius_above_quarter
    (t : unitInterval) (r : C30RTrueSignedBand) (h : (1/4:ℝ)≤r.val) :
    actualSignedBandInwardNormal t r=r := by
  apply Subtype.ext
  change (1-t.val)*r.val+t.val*max r.val (1/4)=r.val
  rw [max_eq_left h]
  ring

private theorem actual_signed_band_normal_inward_reaches_strictly_positive_radius (r : C30RTrueSignedBand) :
    0<(actualSignedBandInwardNormal 1 r).val := by
  change 0<(1-(1:ℝ))*r.val+1*max r.val (1/4)
  simp only [sub_self,zero_mul,one_mul,zero_add]
  exact (show (0:ℝ)<1/4 by norm_num).trans_le (le_max_right _ _)

universe u v w
variable {X : Type u} [TopologicalSpace X] {I : Type v}
variable {Y : I→Type w} [∀i,TopologicalSpace (Y i)]

theorem the_true_signed_finite_collar_has_one_inward_homotopy_to_the_unchanged_original_positive_open_half_at_the_same_angles
    (s : X→ℝ) (sc : Continuous s) :
    let U : Set X := {x|-(1/2:ℝ)<s x}
    let V : Set X := {x|s x<(1/2:ℝ)}
    let P : Set X := {x|0<s x}
    let B := U∩V
    ∀ (W : I→Set B) (wo : ∀i,IsOpen (W i))
      (sep : Pairwise fun i j=>Disjoint (W i) (W j)) (cover : ∀x,∃ i,x∈W i)
      (J : ∀i,(W i)≃ₜY i×C30RTrueSignedBand)
      (read : ∀i x,(J i x).2.val=s x.val.val),
      ∃ push : C(U,P),
        Nonempty ((⟨Subtype.val,continuous_subtype_val⟩ : C(U,X)).Homotopy
          ((⟨Subtype.val,continuous_subtype_val⟩ : C(P,X)).comp push)) := by
  classical
  intro U V P B W wo sep cover J read
  let S (i : I) : Set X := Subtype.val '' W i
  have Bo : IsOpen B := (isOpen_lt continuous_const sc).inter (isOpen_lt sc continuous_const)
  have Sopen (i : I) : IsOpen (S i) := Bo.isOpenMap_subtype_val _ (wo i)
  let Z := unitInterval×U
  let current : Z→X := fun z=>z.2.val
  have currentC : Continuous current := continuous_subtype_val.comp continuous_snd
  let ref (i : I) (t : unitInterval) (x : W i) : X :=
    ((J i).symm ((J i x).1,actualSignedBandInwardNormal t (J i x).2)).val.val
  let F (z : Z) : X :=
    if far : s (current z)<(1/2:ℝ) then
      let x : B := ⟨current z,⟨z.2.property,far⟩⟩
      let i := (cover x).choose
      ref i z.1 ⟨x,(cover x).choose_spec⟩
    else current z
  have chooseRoom (x : B) (i : I) (hx : x∈W i) : (cover x).choose=i := by
    by_contra ne
    exact Set.disjoint_left.mp (sep ne) (cover x).choose_spec hx
  have readF (z : Z) (far : s (current z)<(1/2:ℝ)) (i : I)
      (hi : (⟨current z,⟨z.2.property,far⟩⟩ : B)∈W i) :
      F z=ref i z.1 ⟨⟨current z,⟨z.2.property,far⟩⟩,hi⟩ := by
    let b : B := ⟨current z,⟨z.2.property,far⟩⟩
    have eq := chooseRoom b i hi
    subst i
    exact dif_pos far
  have fixed (z : Z) (hz : (1/4:ℝ)≤s (current z)) : F z=current z := by
    by_cases h : s (current z)<(1/2:ℝ)
    · let b : B := ⟨current z,⟨z.2.property,h⟩⟩
      let i := (cover b).choose
      let x : W i := ⟨b,(cover b).choose_spec⟩
      have qr : (1/4:ℝ)≤(J i x).2.val := (read i x).symm ▸ hz
      rw [readF z h i x.property]
      change ((J i).symm ((J i x).1,actualSignedBandInwardNormal z.1 (J i x).2)).val.val=current z
      rw [actual_signed_band_normal_inward_keeps_every_true_radius_above_quarter z.1 _ qr,
        Prod.eta,(J i).symm_apply_apply]
    · exact dif_neg h
  have FContinuous : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases ge : (1/4:ℝ)<s (current z)
    · have H : {y : Z | (1/4:ℝ)<s (current y)}∈𝓝 z :=
        (isOpen_lt continuous_const (sc.comp currentC)).mem_nhds ge
      apply (currentC.continuousAt (x:=z)).congr_of_eventuallyEq
      exact Filter.mem_of_superset H (fun _ hh=>fixed _ hh.le)
    · have xLt : s (current z)<(1/2:ℝ) := (le_of_not_gt ge).trans_lt (by norm_num)
      let b : B := ⟨current z,⟨z.2.property,xLt⟩⟩
      obtain ⟨i,hi⟩ := cover b
      let T : Set Z := current ⁻¹' S i
      have To : IsOpen T := (Sopen i).preimage currentC
      have Tz : z∈T := ⟨b,hi,rfl⟩
      have mem (q : T) : ∃ h : current q.val∈B,(⟨current q.val,h⟩ : B)∈W i := by
        obtain ⟨v,hv,e⟩ := q.property
        exact ⟨e ▸ v.property,(Subtype.ext e.symm : (⟨current q.val,e ▸ v.property⟩ : B)=v).symm ▸ hv⟩
      let x (q : T) : W i := ⟨⟨current q.val,(mem q).choose⟩,(mem q).choose_spec⟩
      have xc : Continuous x := ((currentC.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      let t (q : T) : unitInterval := q.val.1
      have tc : Continuous t := continuous_fst.comp continuous_subtype_val
      have rc : Continuous (fun q : T=>ref i (t q) (x q)) := by
        exact (continuous_subtype_val.comp continuous_subtype_val).comp
          ((J i).symm.continuous.comp
            ((continuous_fst.comp ((J i).continuous.comp xc)).prodMk
              (actual_signed_band_inward_normal_is_continuous.comp
                (tc.prodMk (continuous_snd.comp ((J i).continuous.comp xc))))))
      have Fc : ContinuousOn F T := by
        apply continuousOn_iff_continuous_restrict.mpr
        exact rc.congr (fun q=>by
          change ref i q.val.1 (x q)=F q.val
          exact (readF q.val (mem q).choose.2 i (x q).property).symm)
      exact (Fc z Tz).continuousAt (To.mem_nhds Tz)
  have initial (x : U) : F (0,x)=x.val := by
    by_cases far : s x.val<(1/2:ℝ)
    · let b : B := ⟨x.val,⟨x.property,far⟩⟩
      let i := (cover b).choose
      let y : W i := ⟨b,(cover b).choose_spec⟩
      rw [readF (0,x) far i y.property]
      change ((J i).symm ((J i y).1,actualSignedBandInwardNormal 0 (J i y).2)).val.val=x.val
      rw [actual_signed_band_normal_inward_starts_at_same_radius,Prod.eta,(J i).symm_apply_apply]
    · exact dif_neg far
  have final (x : U) : F (1,x)∈P := by
    by_cases far : s x.val<(1/2:ℝ)
    · let b : B := ⟨x.val,⟨x.property,far⟩⟩
      let i := (cover b).choose
      let y : W i := ⟨b,(cover b).choose_spec⟩
      rw [readF (1,x) far i y.property]
      change 0<s ((J i).symm ((J i y).1,actualSignedBandInwardNormal 1 (J i y).2)).val.val
      rw [←read i, (J i).apply_symm_apply]
      exact actual_signed_band_normal_inward_reaches_strictly_positive_radius (J i y).2
    · change 0<s (F (1,x))
      rw [show F (1,x)=x.val from dif_neg far]
      exact (show (0:ℝ)<1/2 by norm_num).trans_le (le_of_not_gt far)
  let push : C(U,P) := ⟨fun x=>⟨F (1,x),final x⟩,
    (FContinuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  exact ⟨push,⟨⟨⟨F,FContinuous⟩,initial,fun _=>rfl⟩⟩⟩

#print axioms the_true_signed_finite_collar_has_one_inward_homotopy_to_the_unchanged_original_positive_open_half_at_the_same_angles
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
