import TOD2_REALIZATION_KN_ACTUAL_SPHERICAL_COLLAR_TRANSITION_R6
import TOD2_REALIZATION_KN_ACTUAL_SIGNED_CLOCK_WINDOW_SEPARATION_R2

/-! The two signed collars in the physical Kerr–Newman model
have the same actual exterior, and the different root faces remain
Hausdorff. The separation uses the true radial primitive, so both
subextremal and extremal parameters are included. -/
namespace EMClassification.KNConverse
open Set EMClassification.ConverseGlue
noncomputable section
set_option autoImplicit false

def knCollarSign (s:Bool) : ℝ := if s then 1 else -1

abbrev knOriginalAllSignedTransitions (P:Parameters) (lo hi:ℝ)
    (hl:lo<outer P) (hh:outer P<hi) :
    (i:Bool) → OpenPartialHomeomorph (KNSignedCollarCarrier lo hi) (KNExteriorCarrier P) :=
  fun i=>knOriginalSphericalCollarTransition P (knCollarSign i) lo hi hl hh

theorem kn_spherical_transition_same_original_radius
    (P:Parameters) (s lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi)
    (c:KNSignedCollarCarrier lo hi)
    (hc:c∈(knOriginalSphericalCollarTransition P s lo hi hl hh).source) :
    ((knOriginalSphericalCollarTransition P s lo hi hl hh) c).2.1.val=c.2.1.val := by
  change outer P<c.2.1.val at hc
  change (knSignedCollarToExterior P s lo hi c).2.1.val=_
  simp [knSignedCollarToExterior,hc]

theorem kn_spherical_transition_same_original_clock
    (P:Parameters) (s lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi)
    (c:KNSignedCollarCarrier lo hi) :
    ((knOriginalSphericalCollarTransition P s lo hi hl hh) c).1=
      c.1-s*originalKNExteriorClockCorrection P c.2.1.val := rfl

theorem kn_original_same_signed_collars_gluing_isHausdorff
    (P:Parameters) (lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi) :
    T2Space (Space (knOriginalAllSignedTransitions P lo hi hl hh)) := by
  let E := knOriginalAllSignedTransitions P lo hi hl hh
  let X := KNExteriorCarrier P
  let C := KNSignedCollarCarrier lo hi
  have cx : Continuous (fun x:X=>x.2.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have cc : Continuous (fun c:C=>c.2.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have In (i:Bool) (c:C) : c∈(E i).source ↔ outer P<c.2.1.val := Iff.rfl
  have r (i:Bool) (c:C) (h:c∈(E i).source) : ((E i) c).2.1.val=c.2.1.val :=
    kn_spherical_transition_same_original_radius P (knCollarSign i) lo hi hl hh c h
  have t (i:Bool) (c:C) : ((E i) c).1=c.1-knCollarSign i*originalKNExteriorClockCorrection P c.2.1.val :=
    kn_spherical_transition_same_original_clock P (knCollarSign i) lo hi hl hh c
  apply original_collar_gluing_isHausdorff E
  · intro i c hc x
    let m := (outer P+x.2.1.val)/2
    let V : Set X := {z|m<z.2.1.val}
    let W : Set C := {z|z.2.1.val<m}
    have xo : outer P<x.2.1.val := x.2.1.property
    have co : c.2.1.val≤outer P := le_of_not_gt (fun h=>hc ((In i c).2 h))
    refine ⟨V,W,isOpen_lt continuous_const cx,isOpen_lt cc continuous_const,?_,?_,?_⟩
    · change m<x.2.1.val
      unfold m
      linarith
    · change c.2.1.val<m
      unfold m
      linarith
    · rw [Set.disjoint_left]
      rintro _ a ⟨y,hy,rfl⟩
      change m<((E i) y).2.1.val at a
      rw [r i y hy.1] at a
      exact (not_lt_of_ge (le_of_lt a)) hy.2
  · intro i j Nij c d hc hd
    let A := |c.1|+1
    let B := |d.1|+1
    obtain ⟨δ,Hδ,Q⟩ := kn_original_opposite_radial_clocks_separate_bounded_windows P A B
    let V : Set C := {y|y.2.1.val<outer P+δ}∩{y | |y.1| < A}
    let W : Set C := {y|y.2.1.val<outer P+δ}∩{y | |y.1| < B}
    have co : c.2.1.val≤outer P := le_of_not_gt (fun h=>hc ((In i c).2 h))
    have do' : d.2.1.val≤outer P := le_of_not_gt (fun h=>hd ((In j d).2 h))
    have O : IsOpen {y:C | y.2.1.val<outer P+δ} := isOpen_lt cc continuous_const
    refine ⟨V,W,O.inter (isOpen_lt continuous_fst.abs continuous_const),
      O.inter (isOpen_lt continuous_fst.abs continuous_const),?_,?_,?_⟩
    · refine ⟨?_,?_⟩
      · change c.2.1.val<outer P+δ
        linarith
      · change |c.1|<A
        unfold A
        linarith
    · refine ⟨?_,?_⟩
      · change d.2.1.val<outer P+δ
        linarith
      · change |d.1|<B
        unfold B
        linarith
    · rw [Set.disjoint_left]
      rintro z ⟨a,ha,az⟩ ⟨b,hb,bz⟩
      have Ra : a.2.1.val=z.2.1.val := (r i a ha.1).symm.trans (congrArg (fun x:X=>x.2.1.val) az)
      have Rb : b.2.1.val=z.2.1.val := (r j b hb.1).symm.trans (congrArg (fun x:X=>x.2.1.val) bz)
      have Ta : a.1=z.1+knCollarSign i*originalKNExteriorClockCorrection P z.2.1.val := by
        have T := (t i a).symm.trans (congrArg Prod.fst az)
        rw [Ra] at T
        linarith
      have Tb : b.1=z.1+knCollarSign j*originalKNExteriorClockCorrection P z.2.1.val := by
        have T := (t j b).symm.trans (congrArg Prod.fst bz)
        rw [Rb] at T
        linarith
      have Ar : |a.1|≤A := le_of_lt ha.2.2
      have Br : |b.1|≤B := le_of_lt hb.2.2
      have Vr : z.2.1.val<outer P+δ := by rw [←Ra];exact ha.2.1
      have zr : outer P<z.2.1.val := z.2.1.property
      rw [Ta] at Ar
      rw [Tb] at Br
      cases i <;> cases j
      · exact Nij rfl
      · have Ar' : |-z.1+originalKNExteriorClockCorrection P z.2.1.val|≤A := by
          have E' : -z.1+originalKNExteriorClockCorrection P z.2.1.val=
              -(z.1+knCollarSign false*originalKNExteriorClockCorrection P z.2.1.val) := by
            norm_num [knCollarSign]
            ring
          rwa [E',abs_neg]
        have Br' : |-z.1-originalKNExteriorClockCorrection P z.2.1.val|≤B := by
          have E' : -z.1-originalKNExteriorClockCorrection P z.2.1.val=
              -(z.1+knCollarSign true*originalKNExteriorClockCorrection P z.2.1.val) := by
            norm_num [knCollarSign]
            ring
          rwa [E',abs_neg]
        exact Q z.2.1.val zr Vr (-z.1) Ar' Br'
      · have Ar' : |z.1+originalKNExteriorClockCorrection P z.2.1.val|≤A := by
          simpa [knCollarSign] using Ar
        have Br' : |z.1-originalKNExteriorClockCorrection P z.2.1.val|≤B := by
          simpa [knCollarSign,sub_eq_add_neg] using Br
        exact Q z.2.1.val zr Vr z.1 Ar' Br'
      · exact Nij rfl

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_spherical_transition_same_original_radius
#print axioms EMClassification.KNConverse.kn_spherical_transition_same_original_clock
#print axioms EMClassification.KNConverse.kn_original_same_signed_collars_gluing_isHausdorff
