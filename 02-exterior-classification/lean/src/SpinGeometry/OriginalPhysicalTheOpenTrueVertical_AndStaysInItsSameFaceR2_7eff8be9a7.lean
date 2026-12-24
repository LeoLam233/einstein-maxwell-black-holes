import C30RSeatSpin.OriginalPhysicalOneTrueClosedVerticalStripIsItsOwnCompactConvexPolygonEvenAtCollapsedEndsR2
import Mathlib.Topology.Order.IntermediateValue

/-! Open strips between two actual neighbour graphs are connected in their
very same face. Their topological closure in the receiving plane is
exactly the original closed strip, including either possibly pinched
end. Thus a genuine local two-cell comes with its full compact convex
polygon model, preserving the literal horizontal projection. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "E" => ℝ×ℝ

def originalActualOpenVerticalBand (a b : ℝ) (lo hi : C(Icc a b,ℝ)) : Set E :=
  {z | ∃ h : z.1∈Ioo a b,lo ⟨z.1,Ioo_subset_Icc_self h⟩<z.2 ∧ z.2<hi ⟨z.1,Ioo_subset_Icc_self h⟩}

theorem the_same_actual_open_vertical_band_has_exact_compact_polygonal_closure
    (a b : ℝ) (ab : a<b) (lo hi : C(Icc a b,ℝ))
    (ordered : ∀t,lo t≤hi t) (gap : ∀t : Icc a b,t.val∈Ioo a b→lo t<hi t) :
    let U := originalActualOpenVerticalBand a b lo hi
    IsOpen U ∧ IsPreconnected U ∧ U.Nonempty ∧
      ∃ L R : Bool, let K := originalActualConvexVerticalPolygon a b L R
      IsCompact K ∧ Convex ℝ K ∧
      ∃ e : K ≃ₜ closure U,∀z,(e z).val.1=z.val.1 := by
  intro U
  let J := Icc a b
  let clip (t : ℝ) : J := ⟨max a (min b t),le_max_left _ _,max_le ab.le (min_le_left _ _)⟩
  have clipC : Continuous clip :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have own (t : J) : clip t.val=t := by
    apply Subtype.ext
    change max a (min b t.val)=t.val
    rw [min_eq_right t.property.2,max_eq_right t.property.1]
  let L (t : ℝ) := lo (clip t)
  let H (t : ℝ) := hi (clip t)
  have LC : Continuous L := lo.continuous.comp clipC
  have HC : Continuous H := hi.continuous.comp clipC
  have openBand : U=(Prod.fst ⁻¹' Ioo a b)∩({z : E | L z.1<z.2}∩{z : E | z.2<H z.1}) := by
    ext z
    constructor
    · rintro ⟨h,hl,hh⟩
      change z.1∈Ioo a b ∧ L z.1<z.2 ∧ z.2<H z.1
      refine ⟨h,?_⟩
      change lo (clip z.1)<z.2 ∧ z.2<hi (clip z.1)
      rw [own (⟨z.1,Ioo_subset_Icc_self h⟩ : J)]
      exact ⟨hl,hh⟩
    · rintro ⟨h,hl,hh⟩
      refine ⟨h,?_⟩
      have hl' : lo (clip z.1)<z.2 := hl
      have hh' : z.2<hi (clip z.1) := hh
      rw [own (⟨z.1,Ioo_subset_Icc_self h⟩ : J)] at hl' hh'
      exact ⟨hl',hh'⟩
  have openU : IsOpen U := openBand.symm ▸ (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt (LC.comp continuous_fst) continuous_snd).inter
     (isOpen_lt continuous_snd (HC.comp continuous_fst)))
  let m (z : E) := (z.1,L z.1+z.2*(H z.1-L z.1))
  have mc : Continuous m := continuous_fst.prodMk
    ((LC.comp continuous_fst).add (continuous_snd.mul ((HC.sub LC).comp continuous_fst)))
  let Q := Ioo a b ×ˢ Ioo (0:ℝ) 1
  let Qc := Icc a b ×ˢ Icc (0:ℝ) 1
  have Qexact : m '' Q=U := by
    ext z
    rw [openBand]
    constructor
    · rintro ⟨t,ht,rfl⟩
      have B : 0<H t.1-L t.1 := by
        change 0<hi (clip t.1)-lo (clip t.1)
        rw [own (⟨t.1,Ioo_subset_Icc_self ht.1⟩ : J)]
        exact sub_pos.mpr (gap _ ht.1)
      refine ⟨ht.1,?_⟩
      change L t.1<L t.1+t.2*(H t.1-L t.1) ∧ L t.1+t.2*(H t.1-L t.1)<H t.1
      have first := mul_pos ht.2.1 B
      have second := mul_lt_mul_of_pos_right ht.2.2 B
      constructor <;> linarith only [first,second]
    · rintro ⟨h,loY,hiY⟩
      have loY' : L z.1<z.2 := loY
      have hiY' : z.2<H z.1 := hiY
      have pos := sub_pos.mpr (loY'.trans hiY')
      let t := (z.2-L z.1)/(H z.1-L z.1)
      have t₀ : 0<t := div_pos (sub_pos.mpr loY') pos
      have t₁ : t<1 := (div_lt_one pos).mpr (sub_lt_sub_right hiY' _)
      refine ⟨(z.1,t),⟨h,t₀,t₁⟩,Prod.ext rfl ?_⟩
      change L z.1+((z.2-L z.1)/(H z.1-L z.1))*(H z.1-L z.1)=z.2
      rw [div_mul_cancel₀ _ pos.ne']
      ring
  have nonempty : U.Nonempty := by
    rw [←Qexact]
    exact ⟨m ((a+b)/2,1/2),⟨((a+b)/2,1/2),⟨⟨by linarith,by linarith⟩,by norm_num,by norm_num⟩,rfl⟩⟩
  have pre : IsPreconnected U := Qexact ▸ (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ mc.continuousOn
  have qClosed : closure Q=Qc := by
    change closure (Ioo a b ×ˢ Ioo (0:ℝ) 1)=Icc a b ×ˢ Icc (0:ℝ) 1
    rw [closure_prod_eq,closure_Ioo ab.ne,closure_Ioo zero_ne_one]
  have qcC : IsCompact Qc := isCompact_Icc.prod isCompact_Icc
  have eqClosure : closure U=m '' Qc := by
    apply le_antisymm (closure_minimal (Qexact ▸ image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
      (qcC.image mc).isClosed)
    rintro _ ⟨z,hz,rfl⟩
    have sub : Q⊆m ⁻¹' closure U := fun t ht=>subset_closure (Qexact ▸ ⟨t,ht,rfl⟩)
    exact closure_minimal sub (isClosed_closure.preimage mc) (qClosed.symm ▸ hz)
  let S := originalActualClosedVerticalStrip a b lo hi
  let e (z : S) : E := (z.val.1.val,z.val.2)
  have ec : Continuous e :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  have images : range e=m '' Qc := by
    ext z
    constructor
    · rintro ⟨⟨⟨x,y⟩,hL,hH⟩,rfl⟩
      have low : L x.val≤y := by change lo (clip x.val)≤y; rwa [own x]
      have high : y≤H x.val := by change y≤hi (clip x.val); rwa [own x]
      by_cases pos : 0<H x.val-L x.val
      · let t := (y-L x.val)/(H x.val-L x.val)
        have t₀ : 0≤t := div_nonneg (sub_nonneg.mpr low) pos.le
        have t₁ : t≤1 := (div_le_one pos).mpr (sub_le_sub_right high _)
        refine ⟨(x.val,t),⟨x.property,t₀,t₁⟩,Prod.ext rfl ?_⟩
        change L x.val+((y-L x.val)/(H x.val-L x.val))*(H x.val-L x.val)=y
        rw [div_mul_cancel₀ _ pos.ne']
        ring
      · have eq : L x.val=y := le_antisymm low
          (high.trans (sub_nonpos.mp (le_of_not_gt pos)))
        refine ⟨(x.val,0),⟨x.property,le_rfl,zero_le_one⟩,Prod.ext rfl ?_⟩
        change L x.val+0*(H x.val-L x.val)=y
        simpa only [zero_mul,add_zero] using eq
    · rintro ⟨z,hz,rfl⟩
      let x : J := ⟨z.1,hz.1⟩
      have hgap : 0≤H z.1-L z.1 := sub_nonneg.mpr (ordered (clip z.1))
      have loM : L z.1≤(m z).2 := le_add_of_nonneg_right (mul_nonneg hz.2.1 hgap)
      have hiM : (m z).2≤H z.1 := by
        have bnd := mul_le_mul_of_nonneg_right hz.2.2 hgap
        change L z.1+z.2*(H z.1-L z.1)≤H z.1
        linarith only [bnd]
      have ident : clip z.1=x := own x
      have low : lo x≤(m z).2 := by
        change lo (clip z.1)≤(m z).2 at loM
        rwa [ident] at loM
      have high : (m z).2≤hi x := by
        change (m z).2≤hi (clip z.1) at hiM
        rwa [ident] at hiM
      exact ⟨⟨(x,(m z).2),low,high⟩,rfl⟩
  have embed : Injective e := by
    intro p q eq
    apply Subtype.ext
    have first : p.val.1.val=q.val.1.val := congrArg (fun z : E=>z.1) eq
    have second : p.val.2=q.val.2 := congrArg (fun z : E=>z.2) eq
    exact Prod.ext (Subtype.ext first) second
  obtain ⟨l,h,_,_,Kc,Kconv,M,read⟩ :=
    the_true_closed_vertical_strip_has_its_own_compact_convex_polygon_even_when_either_original_end_pinches
      a b ab lo hi ordered gap
  let K := originalActualConvexVerticalPolygon a b l h
  have dest (z : K) : e (M z)∈closure U :=
    eqClosure.symm ▸ images ▸ ⟨M z,rfl⟩
  let map (z : K) : closure U := ⟨e (M z),dest z⟩
  have mapC : Continuous map := (ec.comp M.continuous).subtype_mk _
  have inj : Injective map := fun p q eq=>M.injective (embed (congrArg Subtype.val eq))
  have sur : Surjective map := by
    intro z
    obtain ⟨w,eq⟩ : z.val∈range e := images.symm ▸ eqClosure ▸ z.property
    exact ⟨M.symm w,Subtype.ext (by change e (M (M.symm w))=z.val; rwa [M.apply_symm_apply])⟩
  let F := Equiv.ofBijective map ⟨inj,sur⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp Kc
  have Fc : Continuous F := mapC
  exact ⟨openU,pre,nonempty,l,h,Kc,Kconv,Fc.homeoOfEquivCompactToT2,read⟩

theorem original_vertical_band_with_no_actual_frontier_and_one_interior_point_stays_in_the_same_face
    (a b : ℝ) (ab : a<b) (lo hi : C(Icc a b,ℝ))
    (ordered : ∀t,lo t≤hi t) (openGap : ∀t : Icc a b,t.val∈Ioo a b→lo t<hi t)
    (F : Set E) (Fo : IsOpen F)
    (noFrontier : Disjoint (originalActualOpenVerticalBand a b lo hi) (frontier F))
    (p : E) (inBand : p∈originalActualOpenVerticalBand a b lo hi) (inFace : p∈F) :
    originalActualOpenVerticalBand a b lo hi⊆F := by
  let U := originalActualOpenVerticalBand a b lo hi
  have pre : IsPreconnected U := (the_same_actual_open_vertical_band_has_exact_compact_polygonal_closure
    a b ab lo hi ordered openGap).2.1
  have separated : Disjoint F (closure F)ᶜ := Set.disjoint_left.mpr (by
    intro z h₁ h₂
    exact h₂ (subset_closure h₁))
  have inside : U⊆F∪(closure F)ᶜ := by
    intro q hq
    by_cases qF : q∈F
    · exact Or.inl qF
    · exact Or.inr (fun h=>Set.disjoint_left.mp noFrontier hq
        ⟨h,fun a=>qF (interior_subset a)⟩)
  exact pre.subset_left_of_subset_union Fo isClosed_closure.isOpen_compl separated inside ⟨p,inBand,inFace⟩

#print axioms the_same_actual_open_vertical_band_has_exact_compact_polygonal_closure
#print axioms original_vertical_band_with_no_actual_frontier_and_one_interior_point_stays_in_the_same_face
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

