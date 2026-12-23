import Partners
import NetworkDilation
import PartnersStripBounds
import DenomReturn
import Descent

/-! From many vanishing third differences to a bounded quadratic model. -/
noncomputable section
namespace Cyclic
set_option autoImplicit false

theorem strip_description : Partners.Strip.Statement :=
  Partners.Strip.of_alphabet (Network.Dilation.alphabet Partners.rows)

theorem fixed_return : Denom.Return.FixedStatement :=
  Denom.Return.fixed_statement Partners.rows strip_description

theorem quadratic_agreement : Descent.Statement :=
  Descent.statement fixed_return

#print axioms strip_description
#print axioms fixed_return
#print axioms quadratic_agreement
end Cyclic
