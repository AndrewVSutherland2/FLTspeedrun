module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Expansion

/-!
# Pushforward and expansion identities
-/

@[expose] public section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S X : Type}

theorem Separates.injective {V : View S X} (h : V.Separates) : Function.Injective V.encode :=
  fun x y he => h fun s => (V.rel_layout_encode s x y).mp (congrFun he s)

@[simp] theorem comap_encode [Finite X] (V : View S X) : V.layout.view.comap V.encode = V := by
  ext; simp

@[simp] theorem supp_layout (V : View S X) : V.layout.supp = V.supp := by
  ext s
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨a,ha⟩ := Quotient.exists_rep (x s)
    obtain ⟨b,hb⟩ := Quotient.exists_rep (y s)
    exact ⟨a,b,fun e => h (ha.symm.trans ((Quotient.sound e).trans hb))⟩
  · exact fun ⟨x, y, h⟩ => ⟨V.encode x, V.encode y, fun k => h ((V.rel_layout_encode ..).mp k)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
